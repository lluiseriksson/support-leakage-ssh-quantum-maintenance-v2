"""Pytest suite for deterministic full (4*ell+2)-dim GKLS numerical verification."""

from __future__ import annotations

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT / "src") not in sys.path:
    sys.path.insert(0, str(ROOT / "src"))

import gkls_numerics as gn


def test_4d_dichotomy_and_corridor() -> None:
    res = gn.run_4d_benchmarks()
    assert res["a_direct_error"] < 1e-15
    assert abs(res["a_rot_direct"]) < 1e-15
    assert res["fitted_rapid_slope_error"] < 1e-4
    assert res["fitted_corridor_slope_error"] < 2e-3
    assert 0.90 <= res["q_over_at_min_1e4_1e1"] <= 1.0001
    assert res["q_over_at_max_1e4_1e1"] <= 1.0001
    assert res["rot_max_entropy_drift"] < 1e-14
    assert res["rot_min_q_over_t"] < 1e-7
    assert abs(res["rot_rapid_power_at_1e7"]) < 1e-6


def test_full_superoperator_crosscheck_and_direct_sum() -> None:
    for ell in (2, 3):
        xc = gn.cross_check_full_vectorized_davies(ell=ell)
        assert xc["pq_coherence_max"] < 1e-15
        assert xc["bulk_offdiag_max"] < 1e-15
        assert xc["power_rel_error"] < 1e-12
        assert xc["q_abs_error"] < 1e-15


def test_ssh_completeness_and_exponent_transmutation() -> None:
    ssh = gn.run_ssh_completeness_and_gkls_sweeps()
    for key in ("zeta_037", "zeta_072"):
        c = ssh["completeness"][key]
        assert c["max_w_far_error"] < 1e-15
        assert c["max_leakage_sum_error"] < 1e-15
        assert c["logical_slope_error"] < 1e-3
        assert c["leakage_slope_error"] < 1e-3

    exps = ssh["gkls_fixed_latency"]["fitted_exponents"]
    assert exps["exact_filter"]["relative_diff"] < 2e-3
    assert exps["soft_q0"]["relative_diff"] < 0.05
    assert exps["soft_qm"]["relative_diff"] < 0.05
    assert exps["critical_q2m"]["relative_diff"] < 0.05

    rap = ssh["gkls_rapid_ell8"]
    assert rap["slope_rel_error"] < 1e-3
    assert rap["ideal_plateau_at_1e6"] > 0.0
