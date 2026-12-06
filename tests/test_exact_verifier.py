"""Pytest suite for the AST-audited zero-float exact symbolic verifier."""

from __future__ import annotations

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT / "src") not in sys.path:
    sys.path.insert(0, str(ROOT / "src"))

import exact_verifier as ev


def test_zero_float_ast_audit() -> None:
    report = ev.audit_zero_float_ast()
    assert report["violations"] == 0
    assert report["nodes_inspected"] > 100


def test_schrieffer_wolff_and_theorem_2_1() -> None:
    out = ev.verify_schrieffer_wolff_and_theorem_2_1()
    assert out["schrieffer_wolff_offdiag_residual"] == "0"
    assert out["theorem_2_1_linear_coeff_residual"] == "0"


def test_corollary_2_3_and_4d_benchmarks() -> None:
    out = ev.verify_corollary_2_3_and_4d_benchmarks()
    assert out["bench_4d_a_exact"] == "661/2500"
    assert out["bench_4d_rot_a_exact"] == "0"
    assert out["bench_4d_rot_second_order_q"] == "29/500"


def test_odd_ssh_exact_sum_rules() -> None:
    out = ev.verify_odd_ssh_exact_sum_rules()
    assert out["completeness_residual"] == "0"


def test_spectral_nonresonance_and_counterexample() -> None:
    out = ev.verify_spectral_nonresonance_and_counterexample()
    assert out["lamb_shift_superoperator_commutator"] == "0"


def test_binary_entropy_and_exponent_transmutation() -> None:
    out = ev.verify_binary_entropy_and_exponent_transmutation()
    assert out["threshold_verified"] == "min(4m, 2m+q) = 4m iff q >= 2m"
