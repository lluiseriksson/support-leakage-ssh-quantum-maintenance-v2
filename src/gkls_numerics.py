"""Deterministic full (4*ell + 2)-dimensional GKLS verification and vector PDF figures
for ARR-2026-2PYSR8HXMA8RD8RV v2.

Computes:
  1. Explicit 4D benchmark (leaking a = 661/2500 vs Hamiltonian-rotation a = 0),
     including fixed-period refresh power and periodic threshold-corridor power.
  2. Exact odd-SSH diagonalization and Proposition 5.1 / Corollary 5.2 residuals
     for zeta = 0.37 and zeta = 0.72 (ell = 2..40).
  3. Full (4*ell + 2)^2 vectorized Liouvillian cross-check against exact covariant
     reduced Davies evolution at ell = 2, 3 (confirming machine-precision match and
     exact direct-sum preservation P rho_t Q = 0 for coherent logical targets).
  4. Full (4*ell + 2)-dimensional dual-rail SSH Davies GKLS evolution for:
       - Fixed latency tau = 0.08 across ell = 2..22 under exact filter (eps=0),
         soft floor (q=0), intermediate tail (q=m), and critical tail (q=2m);
       - Fixed width ell = 8 across tau in [1e-6, 1e-1] demonstrating logarithmic
         divergence k_B T a_{ell,far} log(1/tau) + O(1) vs exact-filter finite plateau.
  5. Publication-grade vector PDF figures (`figures/fig1_ssh_maintenance.pdf`,
     `figures/fig2_spectral_and_4d.pdf`) and summary JSON (`data/verification_results.json`).
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any

import matplotlib
import numpy as np
from scipy.linalg import eigh, expm

matplotlib.use("Agg")
import matplotlib.pyplot as plt


def von_neumann_entropy(rho: np.ndarray) -> float:
    """Compute von Neumann entropy S(rho) = -Tr(rho log rho) in nats."""
    herm = 0.5 * (rho + rho.conj().T)
    evals = np.linalg.eigvalsh(herm)
    pos = evals[evals > 1e-300]
    return float(-np.sum(pos * np.log(pos)))


def free_energy(rho: np.ndarray, H: np.ndarray, kBT: float = 1.0) -> float:
    """Compute nonequilibrium free energy F(rho) = Tr(H rho) - kBT * S(rho)."""
    energy = float(np.real(np.trace(H @ rho)))
    return energy - kBT * von_neumann_entropy(rho)


def build_superoperator_gkls(
    H: np.ndarray, jumps: list[tuple[float, np.ndarray]]
) -> np.ndarray:
    """Build exact d^2 x d^2 column-stacked Liouvillian superoperator."""
    d = H.shape[0]
    I = np.eye(d, dtype=np.complex128)
    L_super = -1j * (np.kron(I, H) - np.kron(H.T, I))
    for gamma, J in jumps:
        if gamma == 0.0:
            continue
        JdJ = J.conj().T @ J
        L_super += gamma * (
            np.kron(J.conj(), J)
            - 0.5 * np.kron(I, JdJ)
            - 0.5 * np.kron(JdJ.T, I)
        )
    return L_super


def run_4d_benchmarks() -> dict[str, Any]:
    """Run explicit 4D leaking (a = 661/2500) and Hamiltonian-rotation (a = 0) checks."""
    rho0 = np.diag([9.0 / 25.0, 16.0 / 25.0, 0.0, 0.0]).astype(np.complex128)
    H4 = np.diag([0.0, 1.0, 2.0, 3.0]).astype(np.complex128)
    Q = np.diag([0.0, 0.0, 1.0, 1.0]).astype(np.complex128)
    kBT = 1.0

    L1 = np.zeros((4, 4), dtype=np.complex128)
    L1[2, 0] = 0.5
    L1[3, 0] = 0.2
    L1[2, 1] = 0.5

    K = np.zeros((4, 4), dtype=np.complex128)
    K[0, 2] = K[2, 0] = 0.3
    K[1, 3] = K[3, 1] = 0.2

    a_exact = 661.0 / 2500.0  # 0.2644

    # Superoperators: (1) leaking GKLS with K and L1; (2) pure Hamiltonian rotation K (a=0)
    sup_leak = build_superoperator_gkls(K, [(1.0, L1)])
    sup_rot = build_superoperator_gkls(K, [])

    # Direct Tr(Q L(rho0)) check
    vec_rho0 = rho0.reshape(-1, order="F")
    L_rho_leak = (sup_leak @ vec_rho0).reshape((4, 4), order="F")
    a_direct = float(np.real(np.trace(Q @ L_rho_leak)))
    L_rho_rot = (sup_rot @ vec_rho0).reshape((4, 4), order="F")
    a_rot_direct = float(np.real(np.trace(Q @ L_rho_rot)))

    F0 = free_energy(rho0, H4, kBT)

    # Time grid for rapid-refresh scaling
    taus = np.logspace(-7, -1, 25)
    powers_leak: list[float] = []
    q_over_at_leak: list[float] = []
    powers_rot: list[float] = []
    q_over_t_rot: list[float] = []
    ent_drift_rot: list[float] = []

    S0 = von_neumann_entropy(rho0)
    for tau in taus:
        rho_t_leak = (expm(tau * sup_leak) @ vec_rho0).reshape((4, 4), order="F")
        F_t_leak = free_energy(rho_t_leak, H4, kBT)
        powers_leak.append((F0 - F_t_leak) / tau)
        q_leak = float(np.real(np.trace(Q @ rho_t_leak)))
        q_over_at_leak.append(q_leak / (a_exact * tau))

        rho_t_rot = (expm(tau * sup_rot) @ vec_rho0).reshape((4, 4), order="F")
        F_t_rot = free_energy(rho_t_rot, H4, kBT)
        powers_rot.append((F0 - F_t_rot) / tau)
        q_rot = float(np.real(np.trace(Q @ rho_t_rot)))
        q_over_t_rot.append(q_rot / tau)
        ent_drift_rot.append(abs(von_neumann_entropy(rho_t_rot) - S0))

    # Linear fit of P_tau vs log(1/tau) on the 7 smallest times (tau in [1e-7, 3.16e-6])
    x_fit = np.log(1.0 / taus[:7])
    y_fit = np.array(powers_leak[:7])
    slope_leak, intercept_leak = np.polyfit(x_fit, y_fit, 1)

    # Corridor check: r in [1e-6, 1e-2], invert q(tau_r) = r by bisection on [0, 0.2]
    r_grid = np.logspace(-6, -2, 13)
    p_per_list: list[float] = []
    tau_r_list: list[float] = []
    for r in r_grid:
        lo, hi = 0.0, 0.2
        for _ in range(80):
            mid = 0.5 * (lo + hi)
            rho_m = (expm(mid * sup_leak) @ vec_rho0).reshape((4, 4), order="F")
            if float(np.real(np.trace(Q @ rho_m))) < r:
                lo = mid
            else:
                hi = mid
        tau_r = 0.5 * (lo + hi)
        tau_r_list.append(tau_r)
        rho_r = (expm(tau_r * sup_leak) @ vec_rho0).reshape((4, 4), order="F")
        p_per_list.append((F0 - free_energy(rho_r, H4, kBT)) / tau_r)

    slope_corridor, _ = np.polyfit(np.log(1.0 / r_grid[:6]), np.array(p_per_list[:6]), 1)

    # Short-time corridor ratio q(t)/(a t) on [1e-4, 1e-1]
    mask_corridor = (taus >= 1e-4 - 1e-15) & (taus <= 1e-1 + 1e-15)
    q_at_window = np.array(q_over_at_leak)[mask_corridor]

    return {
        "a_exact": a_exact,
        "a_direct": a_direct,
        "a_direct_error": abs(a_direct - a_exact),
        "a_rot_direct": a_rot_direct,
        "fitted_rapid_slope": float(slope_leak),
        "fitted_rapid_slope_error": float(abs(slope_leak - a_exact)),
        "fitted_rapid_intercept": float(intercept_leak),
        "fitted_corridor_slope": float(slope_corridor),
        "fitted_corridor_slope_error": float(abs(slope_corridor - a_exact)),
        "q_over_at_min_1e4_1e1": float(np.min(q_at_window)),
        "q_over_at_max_1e4_1e1": float(np.max(q_at_window)),
        "rot_max_entropy_drift": float(np.max(ent_drift_rot)),
        "rot_min_q_over_t": float(np.min(q_over_t_rot)),
        "rot_rapid_power_at_1e7": float(powers_rot[0]),
        "taus": taus.tolist(),
        "powers_leak": powers_leak,
        "powers_rot": powers_rot,
        "r_grid": r_grid.tolist(),
        "p_per_list": p_per_list,
    }


def odd_ssh_rail_eigh(ell: int, t1: float, t2: float) -> tuple[np.ndarray, np.ndarray]:
    """Exact diagonalization of single odd SSH rail hopping matrix (size 2*ell + 1)."""
    dim = 2 * ell + 1
    H = np.zeros((dim, dim), dtype=np.float64)
    for j in range(ell):
        a_j = 2 * j
        b_j = 2 * j + 1
        a_next = 2 * j + 2
        H[a_j, b_j] = H[b_j, a_j] = t1
        H[a_next, b_j] = H[b_j, a_next] = t2
    evals, evecs = eigh(H)
    return evals, evecs


def kms_spectral_density(
    omega: float,
    delta: float,
    t1: float,
    t2: float,
    eps: float,
    beta: float = 1.0,
    omega_c: float = 10.0,
) -> float:
    """Explicit continuous KMS bath spectral density G(omega) = (2 / (1 + e^{-beta*omega})) * f_even(omega).

    - f_even(omega) = F_pass(|omega|) + eps / (1 + (omega / omega_c)^2)
    - F_pass(|omega|) is a C^1 raised-cosine window centered at |omega| = delta with half-width (t2-t1)/2:
      F_pass(delta) = 1, and F_pass(|omega|) = 0 whenever ||omega| - delta| >= (t2 - t1)/2.
    - Satisfies exact KMS detailed balance G(-omega) = exp(-beta*omega) * G(omega) for all omega in R.
    """
    hw = 0.5 * (t2 - t1)
    dist = abs(abs(omega) - delta)
    if dist < hw:
        f_pass = 0.5 * (1.0 + np.cos(np.pi * dist / hw))
    else:
        f_pass = 0.0
    f_tail = eps / (1.0 + (omega / omega_c) ** 2)
    f_even = f_pass + f_tail
    # Numerically stable evaluation of 2 / (1 + exp(-beta*omega))
    x = beta * omega
    if x >= 0.0:
        kms_factor = 2.0 / (1.0 + np.exp(-x))
    else:
        ex = np.exp(x)
        kms_factor = (2.0 * ex) / (1.0 + ex)
    return float(kms_factor * f_even)


def build_dual_rail_ssh_davies_rates(
    ell: int,
    t1: float,
    t2: float,
    Delta0: float,
    Delta1: float,
    eps: float,
    beta: float = 1.0,
) -> dict[str, Any]:
    """Build exact (4*ell + 2)-dimensional one-particle Davies Pauli rate matrix and coherence rate.

    Basis ordering:
      - Indices 0 .. 2*ell: Rail 0 eigenstates (index `zero_idx` is exact zero mode |0_L>)
      - Indices 2*ell+1 .. 4*ell+1: Rail 1 eigenstates (index `n_rail + zero_idx` is |1_L>)
    Coupling: Hermitian remote-boundary transfer V_sys = S_ell + S_ell^dagger at x = ell.
    """
    delta = Delta1 - Delta0
    assert delta > 2.0 * (t1 + t2), "Non-resonance hypothesis delta > 2(t1+t2) required"

    evals_rail, evecs_rail = odd_ssh_rail_eigh(ell, t1, t2)
    n_rail = 2 * ell + 1
    zero_idx = int(np.argmin(np.abs(evals_rail)))

    energies = np.concatenate([Delta0 + evals_rail, Delta1 + evals_rail])
    dim = 2 * n_rail

    # Remote boundary site A_{r, ell} is index 2*ell in each rail
    far_amps = evecs_rail[2 * ell, :]  # length n_rail, real
    far_weights = far_amps**2
    w_far_num = float(far_weights[zero_idx])

    # Transition rate matrix W[b, a] = rate from |a> to |b> (for a != b), W[a, a] = -sum_{b != a} W[b, a].
    # Under delta > 2(t1+t2), all 4*ell+2 eigenvalues are non-degenerate, and S_ell couples ONLY
    # rail 0 -> rail 1 while S_ell^dagger couples ONLY rail 1 -> rail 0.
    # For a in rail 0, b in rail 1:
    #   Bohr frequency omega = E_b - E_a > 0.
    #   Jump amplitude |<b|S_ell|a>|^2 = far_weights[a] * far_weights[b - n_rail].
    #   Rate |a> -> |b> is G(-omega) * |<b|S_ell|a>|^2 (excitation, absorbs +omega from bath: wait!)
    # Check KMS convention:
    #   In detailed balance with Gibbs state gamma_a proportional to exp(-beta * E_a):
    #   W[b, a] * exp(-beta E_a) = W[a, b] * exp(-beta E_b)
    #   => W[b, a] / W[a, b] = exp(-beta (E_b - E_a)) = exp(-beta * omega).
    #   Since G(-omega) / G(+omega) = exp(-beta * omega), we have:
    #     - Upward transition |a> -> |b> (E_b > E_a, omega = E_b - E_a > 0): rate = G(-omega) * |M_{ba}|^2
    #     - Downward transition |b> -> |a> (E_b > E_a, omega > 0): rate = G(+omega) * |M_{ba}|^2!
    W = np.zeros((dim, dim), dtype=np.float64)
    for i0 in range(n_rail):
        for i1 in range(n_rail):
            a = i0
            b = n_rail + i1
            omega = float(energies[b] - energies[a])  # strictly > 0
            mat_sq = float(far_weights[i0] * far_weights[i1])
            rate_up = kms_spectral_density(-omega, delta, t1, t2, eps, beta) * mat_sq
            rate_dn = kms_spectral_density(omega, delta, t1, t2, eps, beta) * mat_sq
            W[b, a] += rate_up
            W[a, b] += rate_dn

    for idx in range(dim):
        W[idx, idx] = -np.sum(W[:, idx])

    idx0L = zero_idx
    idx1L = n_rail + zero_idx

    # Exact total outgoing rates from |0_L> and |1_L> (for secular coherence decay)
    gamma_out_0L = -float(W[idx0L, idx0L])
    gamma_out_1L = -float(W[idx1L, idx1L])
    coherence_decay_rate = 0.5 * (gamma_out_0L + gamma_out_1L)

    # Exact outward leakage rates from |0_L> and |1_L> to Q (bulk)
    bulk_mask = np.ones(dim, dtype=bool)
    bulk_mask[idx0L] = False
    bulk_mask[idx1L] = False
    leak_from_0L = float(np.sum(W[bulk_mask, idx0L]))
    leak_from_1L = float(np.sum(W[bulk_mask, idx1L]))

    return {
        "dim": dim,
        "energies": energies,
        "W": W,
        "idx0L": idx0L,
        "idx1L": idx1L,
        "bulk_mask": bulk_mask,
        "w_far_num": w_far_num,
        "far_amps": far_amps,
        "coherence_decay_rate": coherence_decay_rate,
        "leak_from_0L": leak_from_0L,
        "leak_from_1L": leak_from_1L,
        "evals_rail": evals_rail,
    }


def evolve_ssh_free_energy_loss(
    model: dict[str, Any],
    p0: float,
    p1: float,
    coh: float,
    tau: float,
    kBT: float = 1.0,
) -> dict[str, float]:
    """Evolve coherent initial logical state rho = [[p0, coh], [coh, p1]] for time tau
    under the full (4*ell + 2)-dimensional Davies generator and return exact F(rho) - F(rho_tau)."""
    dim = model["dim"]
    idx0L = model["idx0L"]
    idx1L = model["idx1L"]
    energies = model["energies"]
    W = model["W"]
    bulk_mask = model["bulk_mask"]

    # Initial population vector
    pop0 = np.zeros(dim, dtype=np.float64)
    pop0[idx0L] = p0
    pop0[idx1L] = p1

    # Exact matrix exponential of the full (4*ell+2)x(4*ell+2) Pauli rate matrix
    pop_t = expm(tau * W) @ pop0
    pop_t = np.maximum(pop_t, 0.0)
    pop_t /= np.sum(pop_t)

    # Exact logical coherence magnitude after time tau
    coh_t = coh * np.exp(-model["coherence_decay_rate"] * tau)

    # Initial logical block and evolved logical block (exact direct sum rho_t = rho_log(t) + diag(pop_bulk(t)))
    rho0_log = np.array([[p0, coh], [coh, p1]], dtype=np.float64)
    rho_t_log = np.array(
        [[pop_t[idx0L], coh_t], [coh_t, pop_t[idx1L]]], dtype=np.float64
    )

    S0 = von_neumann_entropy(rho0_log)
    S_t_log = von_neumann_entropy(rho_t_log)
    bulk_pops = pop_t[bulk_mask]
    pos_bulk = bulk_pops[bulk_pops > 1e-300]
    S_t_bulk = float(-np.sum(pos_bulk * np.log(pos_bulk)))
    S_t = S_t_log + S_t_bulk

    E0 = float(p0 * energies[idx0L] + p1 * energies[idx1L])
    E_t = float(np.dot(energies, pop_t))

    F0 = E0 - kBT * S0
    F_t = E_t - kBT * S_t
    q_t = float(np.sum(bulk_pops))
    a_exact = p0 * model["leak_from_0L"] + p1 * model["leak_from_1L"]
    return {
        "delta_F": F0 - F_t,
        "power": (F0 - F_t) / tau,
        "q_t": q_t,
        "a_exact": a_exact,
        "S_t_bulk": S_t_bulk,
    }


def cross_check_full_vectorized_davies(
    ell: int = 2,
    t1: float = 0.72,
    t2: float = 1.0,
    Delta0: float = 2.0,
    Delta1: float = 6.0,
    eps: float = 2e-3,
    tau: float = 0.08,
) -> dict[str, float]:
    """Build the FULL (4*ell+2)^2 x (4*ell+2)^2 secular Davies superoperator directly
    from Bohr-frequency jump operators A(omega) and verify machine-precision equivalence
    with `evolve_ssh_free_energy_loss`, plus exact P rho_t Q = 0 direct-sum invariance."""
    model = build_dual_rail_ssh_davies_rates(ell, t1, t2, Delta0, Delta1, eps, beta=1.0)
    dim = model["dim"]
    n_rail = 2 * ell + 1
    energies = model["energies"]
    far_amps = model["far_amps"]
    delta = Delta1 - Delta0

    # Coupling operator V_sys = S_ell + S_ell^dagger in energy eigenbasis
    V_eig = np.zeros((dim, dim), dtype=np.complex128)
    for i0 in range(n_rail):
        for i1 in range(n_rail):
            amp = far_amps[i0] * far_amps[i1]
            V_eig[n_rail + i1, i0] = amp
            V_eig[i0, n_rail + i1] = amp

    # Group transitions by Bohr frequency omega = E_a - E_b (Davies convention: A(omega) lowers energy by omega)
    # Using tolerance 1e-11 for exact frequency grouping
    freq_groups: list[tuple[float, np.ndarray]] = []
    for r in range(dim):
        for c in range(dim):
            val = V_eig[r, c]
            if abs(val) < 1e-15:
                continue
            omega = float(energies[c] - energies[r])  # positive = downward transition
            placed = False
            for idx_g, (w_g, mat_g) in enumerate(freq_groups):
                if abs(omega - w_g) < 1e-11:
                    mat_g[r, c] += val
                    placed = True
                    break
            if not placed:
                mat_new = np.zeros((dim, dim), dtype=np.complex128)
                mat_new[r, c] = val
                freq_groups.append((omega, mat_new))

    jumps = [
        (kms_spectral_density(omega, delta, t1, t2, eps, beta=1.0), A_w)
        for omega, A_w in freq_groups
    ]
    H_diag = np.diag(energies).astype(np.complex128)
    L_full = build_superoperator_gkls(H_diag, jumps)

    p0, p1, coh = 0.35, 0.65, 0.25
    rho0 = np.zeros((dim, dim), dtype=np.complex128)
    idx0L, idx1L = model["idx0L"], model["idx1L"]
    rho0[idx0L, idx0L] = p0
    rho0[idx1L, idx1L] = p1
    rho0[idx0L, idx1L] = coh
    rho0[idx1L, idx0L] = coh

    vec_rho_t = expm(tau * L_full) @ rho0.reshape(-1, order="F")
    rho_t_full = vec_rho_t.reshape((dim, dim), order="F")

    # Verify exact P rho_t Q = 0
    P_mask = np.zeros(dim, dtype=bool)
    P_mask[idx0L] = True
    P_mask[idx1L] = True
    Q_mask = ~P_mask
    pq_norm = float(np.max(np.abs(rho_t_full[np.ix_(P_mask, Q_mask)])))
    # Verify bulk off-diagonal coherences also vanish
    rho_bulk = rho_t_full[np.ix_(Q_mask, Q_mask)]
    bulk_offdiag = float(np.max(np.abs(rho_bulk - np.diag(np.diag(rho_bulk)))))

    F0_full = free_energy(rho0, H_diag, kBT=1.0)
    Ft_full = free_energy(rho_t_full, H_diag, kBT=1.0)
    power_full = (F0_full - Ft_full) / tau
    q_full = float(np.real(np.trace(rho_bulk)))

    reduced = evolve_ssh_free_energy_loss(model, p0, p1, coh, tau, kBT=1.0)
    return {
        "ell": ell,
        "dim": dim,
        "superop_dim": dim * dim,
        "pq_coherence_max": pq_norm,
        "bulk_offdiag_max": bulk_offdiag,
        "power_rel_error": abs(power_full - reduced["power"]) / abs(power_full),
        "q_abs_error": abs(q_full - reduced["q_t"]),
    }


def run_ssh_completeness_and_gkls_sweeps() -> dict[str, Any]:
    """Run SSH completeness checks (zeta=0.37, 0.72) and full (4*ell+2) GKLS sweeps."""
    # 1. Exact completeness sum rule residuals for zeta = 0.37 and 0.72, ell = 2..40
    completeness: dict[str, Any] = {}
    for label, zeta in [("zeta_037", 0.37), ("zeta_072", 0.72)]:
        max_w_err = 0.0
        max_leak_err = 0.0
        ells_all = list(range(2, 41))
        w2_vals = []
        w1w_vals = []
        for ell in ells_all:
            evals, evecs = odd_ssh_rail_eigh(ell, zeta, 1.0)
            z_idx = int(np.argmin(np.abs(evals)))
            far_w = evecs[2 * ell, :] ** 2
            w_num = float(far_w[z_idx])
            w_exact = (1.0 - zeta**2) * (zeta ** (2 * ell)) / (1.0 - zeta ** (2 * ell + 2))
            bulk_sum = float(w_num * (np.sum(far_w) - w_num))
            max_w_err = max(max_w_err, abs(w_num - w_exact))
            max_leak_err = max(max_leak_err, abs(bulk_sum - w_exact * (1.0 - w_exact)))
            w2_vals.append(w_num**2)
            w1w_vals.append(bulk_sum)

        # Fit log slopes on ell = 10..30 (well above numerical underflow for zeta=0.37)
        ells_fit = np.array(ells_all[8:25], dtype=np.float64)
        s_log = float(np.polyfit(ells_fit, np.log(w2_vals[8:25]), 1)[0])
        s_leak = float(np.polyfit(ells_fit, np.log(w1w_vals[8:25]), 1)[0])
        completeness[label] = {
            "zeta": zeta,
            "max_w_far_error": max_w_err,
            "max_leakage_sum_error": max_leak_err,
            "fitted_logical_slope": s_log,
            "exact_4_log_zeta": float(4.0 * np.log(zeta)),
            "logical_slope_error": float(abs(s_log - 4.0 * np.log(zeta))),
            "fitted_leakage_slope": s_leak,
            "exact_2_log_zeta": float(2.0 * np.log(zeta)),
            "leakage_slope_error": float(abs(s_leak - 2.0 * np.log(zeta))),
            "ells": ells_all,
            "w2_vals": w2_vals,
            "w1w_vals": w1w_vals,
        }

    # 2. Full (4*ell+2)-dim GKLS fixed-latency sweep for zeta = 0.72, Delta0=2, Delta1=6 (delta=4 > 3.44)
    zeta = 0.72
    t1, t2, Delta0, Delta1 = zeta, 1.0, 2.0, 6.0
    m = -np.log(zeta)
    tau_fixed = 0.08
    p0, p1, coh = 0.35, 0.65, 0.25
    ells_gkls = list(range(2, 23))

    regimes = {
        "exact_filter": lambda l: 0.0,
        "soft_q0": lambda l: 2e-3,
        "soft_qm": lambda l: 2e-3 * (zeta**l),
        "critical_q2m": lambda l: zeta ** (2 * l),
    }
    sweep_powers: dict[str, list[float]] = {k: [] for k in regimes}
    sweep_a_far: dict[str, list[float]] = {k: [] for k in regimes}
    sweep_q_t: dict[str, list[float]] = {k: [] for k in regimes}

    for ell in ells_gkls:
        for name, eps_fn in regimes.items():
            eps = eps_fn(ell)
            model = build_dual_rail_ssh_davies_rates(ell, t1, t2, Delta0, Delta1, eps, beta=1.0)
            res = evolve_ssh_free_energy_loss(model, p0, p1, coh, tau_fixed, kBT=1.0)
            sweep_powers[name].append(res["power"])
            sweep_a_far[name].append(res["a_exact"])
            sweep_q_t[name].append(res["q_t"])

    # Fit effective decay exponents -d/d(ell) log(P_{ell,tau}) on ell = 12..22
    ells_tail = np.array(ells_gkls[10:], dtype=np.float64)
    fitted_exponents: dict[str, dict[str, float]] = {}
    expected_exponents = {
        "exact_filter": 4.0 * m,
        "soft_q0": 2.0 * m,
        "soft_qm": 3.0 * m,
        "critical_q2m": 4.0 * m,
    }
    for name in regimes:
        slope = -float(np.polyfit(ells_tail, np.log(sweep_powers[name][10:]), 1)[0])
        fitted_exponents[name] = {
            "fitted_rate": slope,
            "theoretical_rate": float(expected_exponents[name]),
            "relative_diff": float(abs(slope - expected_exponents[name]) / expected_exponents[name]),
        }

    # 3. Full (4*ell+2)-dim GKLS rapid-refresh sweep at fixed ell = 8
    ell_rapid = 8
    taus_rapid = np.logspace(-6, -1, 21)
    model_soft = build_dual_rail_ssh_davies_rates(
        ell_rapid, t1, t2, Delta0, Delta1, eps=2e-3, beta=1.0
    )
    model_ideal = build_dual_rail_ssh_davies_rates(
        ell_rapid, t1, t2, Delta0, Delta1, eps=0.0, beta=1.0
    )
    p_rapid_soft: list[float] = []
    p_rapid_ideal: list[float] = []
    a_far_ell8 = p0 * model_soft["leak_from_0L"] + p1 * model_soft["leak_from_1L"]
    for tau in taus_rapid:
        p_rapid_soft.append(
            evolve_ssh_free_energy_loss(model_soft, p0, p1, coh, float(tau), kBT=1.0)["power"]
        )
        p_rapid_ideal.append(
            evolve_ssh_free_energy_loss(model_ideal, p0, p1, coh, float(tau), kBT=1.0)["power"]
        )

    slope_ssh_rapid, intercept_ssh_rapid = np.polyfit(
        np.log(1.0 / taus_rapid[:7]), np.array(p_rapid_soft[:7]), 1
    )

    return {
        "completeness": completeness,
        "gkls_fixed_latency": {
            "zeta": zeta,
            "m": float(m),
            "tau": tau_fixed,
            "Delta0": Delta0,
            "Delta1": Delta1,
            "ells": ells_gkls,
            "powers": sweep_powers,
            "a_far": sweep_a_far,
            "q_t": sweep_q_t,
            "fitted_exponents": fitted_exponents,
        },
        "gkls_rapid_ell8": {
            "ell": ell_rapid,
            "dim": model_soft["dim"],
            "eps": 2e-3,
            "a_far_exact": float(a_far_ell8),
            "fitted_slope": float(slope_ssh_rapid),
            "slope_rel_error": float(abs(slope_ssh_rapid - a_far_ell8) / a_far_ell8),
            "fitted_intercept": float(intercept_ssh_rapid),
            "ideal_plateau_at_1e6": float(p_rapid_ideal[0]),
            "taus": taus_rapid.tolist(),
            "powers_soft": p_rapid_soft,
            "powers_ideal": p_rapid_ideal,
        },
    }


def generate_figures(
    bench4d: dict[str, Any], ssh_data: dict[str, Any], fig_dir: Path
) -> list[str]:
    """Generate publication-grade vector PDF figures."""
    fig_dir.mkdir(parents=True, exist_ok=True)
    plt.rcParams.update(
        {
            "font.family": "serif",
            "font.size": 9.5,
            "axes.labelsize": 10,
            "axes.titlesize": 10,
            "legend.fontsize": 8.0,
            "xtick.labelsize": 8.5,
            "ytick.labelsize": 8.5,
            "axes.spines.top": False,
            "axes.spines.right": False,
        }
    )

    # --- Figure 1: Three-panel main SSH figure ---
    fig, axes = plt.subplots(1, 3, figsize=(11.4, 3.45), constrained_layout=True)

    # Panel (a): Exact SSH weights for zeta = 0.72
    c72 = ssh_data["completeness"]["zeta_072"]
    ells_a = np.array(c72["ells"][:21])
    w2_a = np.array(c72["w2_vals"][:21])
    w1w_a = np.array(c72["w1w_vals"][:21])
    axes[0].semilogy(ells_a, w1w_a, "o-", color="#b91c1c", ms=3.5, lw=1.6, label=r"Leakage $w_{\mathrm{far}}(1-w_{\mathrm{far}}) = \Theta(\zeta^{2\ell})$")
    axes[0].semilogy(ells_a, w2_a, "s-", color="#1d4ed8", ms=3.5, lw=1.6, label=r"Logical $w_{\mathrm{far}}^2 = \Theta(\zeta^{4\ell})$")
    axes[0].semilogy(ells_a, 0.72 ** (2 * ells_a), "--", color="#b91c1c", alpha=0.45, lw=1.0, label=r"Upper $\zeta^{2\ell}$")
    axes[0].semilogy(ells_a, 0.72 ** (4 * ells_a), "--", color="#1d4ed8", alpha=0.45, lw=1.0, label=r"Upper $\zeta^{4\ell}$")
    axes[0].set_title(r"(a) Exact SSH weights ($\zeta = 0.72$)")
    axes[0].set_xlabel(r"Membrane width $\ell$")
    axes[0].set_ylabel("Squared transfer weight")
    axes[0].grid(True, which="major", alpha=0.25, ls=":")
    axes[0].legend(loc="lower left", frameon=True, framealpha=0.92)

    # Panel (b): Full (4*ell+2)-dim GKLS fixed-latency power P_{ell, tau}
    gl = ssh_data["gkls_fixed_latency"]
    ells_b = np.array(gl["ells"])
    axes[1].semilogy(ells_b, gl["powers"]["soft_q0"], "o-", color="#b91c1c", ms=3.3, lw=1.6, label=r"Soft floor ($q=0$, $\varepsilon=2\times 10^{-3}$): $2m$")
    axes[1].semilogy(ells_b, gl["powers"]["soft_qm"], "^-", color="#d97706", ms=3.5, lw=1.5, label=r"Partial tail ($q=m$): $3m$")
    axes[1].semilogy(ells_b, gl["powers"]["critical_q2m"], "d--", color="#047857", ms=3.3, lw=1.4, label=r"Critical tail ($q=2m$): $4m$")
    axes[1].semilogy(ells_b, gl["powers"]["exact_filter"], "s-", color="#1d4ed8", ms=3.3, lw=1.6, label=r"Exact filter ($\varepsilon=0$): $4m$")
    axes[1].set_title(r"(b) Full $(4\ell+2)$-dim GKLS ($\tau=0.08$)")
    axes[1].set_xlabel(r"Membrane width $\ell$")
    axes[1].set_ylabel(r"Refresh power $P_{\ell,\tau}$ ($k_B T = 1$)")
    axes[1].grid(True, which="major", alpha=0.25, ls=":")
    axes[1].legend(loc="lower left", frameon=True, framealpha=0.92, fontsize=7.4)

    # Panel (c): Full (4*ell+2)-dim GKLS rapid-refresh singularity at ell = 8 (dim = 34)
    gr = ssh_data["gkls_rapid_ell8"]
    x_c = np.log(1.0 / np.array(gr["taus"]))
    p_soft = np.array(gr["powers_soft"]) * 1e5
    p_ideal = np.array(gr["powers_ideal"]) * 1e5
    asymp = (gr["a_far_exact"] * x_c + gr["fitted_intercept"]) * 1e5
    axes[2].plot(x_c, p_soft, "o", color="#b91c1c", ms=4.0, label=r"Soft tail ($\varepsilon=2\times 10^{-3}$)")
    axes[2].plot(x_c, asymp, "-", color="#7f1d1d", lw=1.4, label=r"$k_B T a_{\ell,\mathrm{far}}\log(1/\tau)+c$")
    axes[2].plot(x_c, p_ideal, "s-", color="#1d4ed8", ms=3.2, lw=1.4, label=r"Exact filter ($\varepsilon=0$, finite)")
    axes[2].set_title(r"(c) Rapid limit at $\ell=8$ ($d=34$ GKLS)")
    axes[2].set_xlabel(r"$\log(1/\tau)$")
    axes[2].set_ylabel(r"Refresh power $P_{8,\tau}$ ($\times 10^{-5}$)")
    axes[2].grid(True, which="major", alpha=0.25, ls=":")
    axes[2].legend(loc="upper left", frameon=True, framealpha=0.92)

    fig1_path = fig_dir / "fig1_ssh_maintenance.pdf"
    fig.savefig(fig1_path, format="pdf")
    plt.close(fig)

    # --- Figure 2: Two-panel spectral non-resonance & 4D dichotomy figure ---
    fig2, axes2 = plt.subplots(1, 2, figsize=(9.6, 3.45), constrained_layout=True)

    # Panel (a): Bohr-frequency band diagram comparing v1 resonant vs v2 non-resonant
    t1_ex, t2_ex = 0.37, 1.0
    s_lo, s_hi = t2_ex - t1_ex, t2_ex + t1_ex  # [0.63, 1.37]

    # Top row (y=1): v1 counterexample delta = 0.5 (2*delta = 1.0 in [0.63, 1.37])
    d_bad = 0.5
    axes2[0].barh(1.0, s_hi - s_lo, left=d_bad + s_lo, height=0.26, color="#fca5a5", edgecolor="#b91c1c", lw=1.0, label=r"Zero-to-bulk bands $\pm\delta\pm s_k$")
    axes2[0].barh(1.0, s_hi - s_lo, left=d_bad - s_hi, height=0.26, color="#fca5a5", edgecolor="#b91c1c", lw=1.0)
    axes2[0].barh(1.0, s_hi - s_lo, left=-d_bad + s_lo, height=0.26, color="#fca5a5", edgecolor="#b91c1c", lw=1.0)
    axes2[0].barh(1.0, s_hi - s_lo, left=-d_bad - s_hi, height=0.26, color="#fca5a5", edgecolor="#b91c1c", lw=1.0)
    axes2[0].plot([d_bad, -d_bad], [1.0, 1.0], "X", color="#111827", ms=7.5, zorder=5, label=r"Logical $\pm\delta$ (collides at $s_k=2\delta$)")

    # Bottom row (y=0): v2 non-resonant delta = 3.0 > 2(t1+t2) = 2.74
    d_ok = 3.0
    axes2[0].barh(0.0, s_hi - s_lo, left=d_ok + s_lo, height=0.26, color="#93c5fd", edgecolor="#1d4ed8", lw=1.0, label=r"Separated bands ($\delta > 2(t_1+t_2)$)")
    axes2[0].barh(0.0, s_hi - s_lo, left=d_ok - s_hi, height=0.26, color="#93c5fd", edgecolor="#1d4ed8", lw=1.0)
    axes2[0].barh(0.0, s_hi - s_lo, left=-d_ok + s_lo, height=0.26, color="#93c5fd", edgecolor="#1d4ed8", lw=1.0)
    axes2[0].barh(0.0, s_hi - s_lo, left=-d_ok - s_hi, height=0.26, color="#93c5fd", edgecolor="#1d4ed8", lw=1.0)
    axes2[0].plot([d_ok, -d_ok], [0.0, 0.0], "o", color="#047857", ms=6.5, zorder=5, label=r"Isolated logical $\pm\delta$ (gap $t_2-t_1$)")
    axes2[0].axvline(0.0, color="#6b7280", ls=":", lw=0.9)
    axes2[0].set_yticks([0.0, 1.0])
    axes2[0].set_yticklabels([r"Non-resonant" + "\n" + r"($\delta=3.0$)", r"Resonant" + "\n" + r"($\delta=0.5$)"])
    axes2[0].set_xlabel(r"Bohr frequency $\omega$ ($t_1=0.37, t_2=1.0$)")
    axes2[0].set_title(r"(a) Spectral band separation vs. $s_k = 2\delta$ collision")
    axes2[0].set_ylim(-0.55, 1.65)
    axes2[0].legend(loc="upper right", frameon=True, framealpha=0.92, fontsize=7.2)

    # Panel (b): 4D dichotomy (a = 661/2500 vs a = 0 Hamiltonian rotation) + corridor law
    x_4d = np.log(1.0 / np.array(bench4d["taus"]))
    axes2[1].plot(x_4d, bench4d["powers_leak"], "o-", color="#b91c1c", ms=3.5, lw=1.5, label=r"Fixed-period $P_\tau^*$ ($a = 661/2500$)")
    axes2[1].plot(
        np.log(1.0 / np.array(bench4d["r_grid"])),
        bench4d["p_per_list"],
        "^--",
        color="#d97706",
        ms=4.0,
        lw=1.3,
        label=r"Periodic corridor $P_{\mathrm{per}}(r)$ vs. $\log(1/r)$",
    )
    axes2[1].plot(
        x_4d,
        bench4d["powers_rot"],
        "s-",
        color="#1d4ed8",
        ms=3.3,
        lw=1.5,
        label=r"Hamiltonian rotation ($a=0$, finite limit)",
    )
    axes2[1].set_title("(b) 4D rapid-maintenance dichotomy & corridor law")
    axes2[1].set_xlabel(r"$\log(1/\tau)$ or $\log(1/r)$")
    axes2[1].set_ylabel(r"Refresh power ($k_B T = 1$)")
    axes2[1].grid(True, which="major", alpha=0.25, ls=":")
    axes2[1].legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=7.6)

    fig2_path = fig_dir / "fig2_spectral_and_4d.pdf"
    fig2.savefig(fig2_path, format="pdf")
    plt.close(fig2)

    return [str(fig1_path), str(fig2_path)]


def run_all_numerics(repo_root: Path) -> dict[str, Any]:
    """Run all deterministic numerical checks, write JSON summary, and build vector PDFs."""
    bench4d = run_4d_benchmarks()
    xcheck_l2 = cross_check_full_vectorized_davies(ell=2)
    xcheck_l3 = cross_check_full_vectorized_davies(ell=3)
    ssh_data = run_ssh_completeness_and_gkls_sweeps()
    figs = generate_figures(bench4d, ssh_data, repo_root / "figures")

    summary = {
        "bench_4d": {
            k: v
            for k, v in bench4d.items()
            if k not in {"taus", "powers_leak", "powers_rot", "r_grid", "p_per_list"}
        },
        "full_superoperator_crosscheck": {"ell2": xcheck_l2, "ell3": xcheck_l3},
        "ssh_completeness": {
            k: {kk: vv for kk, vv in v.items() if kk not in {"ells", "w2_vals", "w1w_vals"}}
            for k, v in ssh_data["completeness"].items()
        },
        "gkls_fixed_latency_exponents": ssh_data["gkls_fixed_latency"]["fitted_exponents"],
        "gkls_rapid_ell8": {
            k: v
            for k, v in ssh_data["gkls_rapid_ell8"].items()
            if k not in {"taus", "powers_soft", "powers_ideal"}
        },
        "figures": [Path(p).name for p in figs],
    }

    data_dir = repo_root / "data"
    data_dir.mkdir(parents=True, exist_ok=True)
    (data_dir / "verification_results.json").write_text(
        json.dumps(summary, indent=2) + "\n", encoding="utf-8"
    )
    return summary


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[1]
    out = run_all_numerics(root)
    print(json.dumps(out, indent=2))
