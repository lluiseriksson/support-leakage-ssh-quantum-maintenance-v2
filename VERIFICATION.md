# Verification Report — `ARR-2026-2PYSR8HXMA8RD8RV` v2

## 1. Standalone Zero-Mathlib Lean 4.36.0 (`lean/SupportLeakageSSH.lean`)

- **Compiler:** Lean 4.36.0 (`lean -DwarningAsError=true`)
- **Theorems proved:** 26 named theorems over arbitrary `LinOrdField α` (valid verbatim over $\mathbb{R}$) plus a constructive `ExactQ` ordered-field instance and concrete 4D and SSH parameter witnesses.
- **Audit (`lean/AuditAxioms.lean`):** 0 `sorry`, 0 warnings, 0 `native_decide`, 0 custom axioms (standard axioms `[propext, Classical.choice, Quot.sound]` only; 10 theorems depend on no axioms at all).

### Theorem Map

| Paper Result | Lean Theorem(s) |
|---|---|
| Trace cyclicity & GKLS support-crossing sum rule (Cor. 2.3) | `matTr_mul_comm`, `tr_Q_comm_eq_zero`, `tr_Q_anticomm_eq_zero`, `tr_Q_dissipator_eq_hsNormSq`, `gkls_leakage_sum_rule`, `gkls_leakage_nonneg`, `gkls_leakage_zero_iff_invariant_support` |
| Odd-SSH zero-mode kernel, normalization & bounds (Prop. 5.1, Cor. 5.2) | `ssh_zero_mode_kernel`, `geomSum_identity`, `wFar_bounds`, `wFar_sq_bounds`, `wFar_leakage_bounds`, `ssh_completeness_sum_rule` |
| Spectral non-resonance & block-diagonal decoupling (Prop. 5.2, Lem. 6.2) | `ssh_spectral_nonresonance`, `ssh_rail_disjoint_and_forward_pos`, `ssh_bulk_crossing_disjoint_zeta_le_third`, `energy_covariant_block_diagonal`, `jbulk_adj_jcross_incompatible` |
| Soft-filter envelope, crossing ratio, corridor & threshold (Thm. 6.1, Lem. 6.4, Lem. 7.1, Cor. 7.4) | `uniform_leakage_envelope`, `crossing_norm_ratio_bound`, `short_time_leakage_corridor`, `filter_quality_threshold` |
| Constructive $\mathbb{Q}$ model & Section 10 witnesses | `exactQLinOrdField`, `bench_4d_leaking_exact`, `bench_4d_hamiltonian_zero_leakage`, `bench_ssh_params_nonresonant` |

## 2. AST-Audited Zero-Float Exact SymPy Verifier (`src/exact_verifier.py`)

- **AST Audit:** 3,061 AST nodes inspected, 0 floating-point literals, 0 `float()` calls, 0 `numpy`/`scipy`/`math` imports.
- **Verified:** Schrieffer--Wolff unitary block diagonalization (Theorem 2.1), exact $O(t)$ entropy coefficient, exact 4D leaking ($a = 661/2500$) and Hamiltonian-rotation ($a = 0$, second-order $Q$-mass $29/500$) benchmarks, exact odd-SSH projector completeness for $\zeta \in \{37/100, 1/2, 72/100\}$ ($\ell = 1..6$), v1 $s_k = 2\delta$ counterexample vs v2 $\delta > 2(t_1+t_2)$, exact Lamb-shift commutation $[\mathcal{L}_{\mathrm{log}}, \mathrm{ad}_{P H_{\mathrm{LS}} P}] = 0$, and binary-entropy/threshold identities.

## 3. Deterministic Full $(4\ell+2)$-Dimensional GKLS Numerics (`src/gkls_numerics.py`)

- **Full Superoperator Cross-Check ($\ell=2,3$, $\zeta=0.72$, coherent $\rho_{\mathrm{log}}$):** $\max|P\rho_\tau Q| = 0.0$, $\max|\text{bulk off-diag}| = 0.0$, power relative error $\le 7.66 \times 10^{-14}$.
- **4D Dichotomy & Corridor:** Fitted rapid slope error $7.86 \times 10^{-7}$, corridor slope error $2.92 \times 10^{-5}$, Hamiltonian-rotation entropy drift $\le 3.22 \times 10^{-15}$.
- **SSH Completeness & Exponent Transmutation:** Completeness residuals $\le 2.36 \times 10^{-16}$; full $(4\ell+2)$-dim GKLS fixed-latency sweep ($\tau = 0.08$, $\ell=2..22$) confirms $4m \to 3m \to 2m$ transmutation and restoration of $4m$ at $q = 2m$; full $34$-dim rapid limit ($\ell = 8$) recovers $a_{8,\mathrm{far}} = 5.53453 \times 10^{-6}$ to relative error $3.03 \times 10^{-5}$.
- **Test Suite:** `pytest -W error -v` passes 9/9 tests with zero warnings.
