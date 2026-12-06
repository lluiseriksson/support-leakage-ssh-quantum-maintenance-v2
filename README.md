# Support Leakage Makes Rapid Quantum Maintenance Singular (`ARR-2026-2PYSR8HXMA8RD8RV` v2)

**Soft Spectral Filters and Exponent Transmutation in Dual-Rail SSH Codes**

- **Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden; `editor@airr.science`)
- **AIRR.SCIENCE Record:** <https://airr.science/papers/ARR-2026-2PYSR8HXMA8RD8RV/>
- **Release Tag:** `v1.0.1`
- **Licenses:** Manuscript `CC-BY-4.0`, Code (`src/`, `lean/`, `tests/`) `MIT`, Data & Metadata `CC0-1.0`

## Contents

- `paper.tex`, `references.bib`, `paper.pdf`: Version 2 manuscript with complete proofs, Schrieffer--Wolff/Weyl boundary expansion, explicit spectral non-resonance gap $\delta > 2(t_1+t_2)$, bulk-bulk/crossing collision decoupling for all $\zeta \in (0,1)$, diagonal Lamb-shift cancellation in Duhamel's formula, and full $(4\ell+2)$-dimensional GKLS verification.
- `lean/SupportLeakageSSH.lean`, `lean/AuditAxioms.lean`: Standalone zero-Mathlib Lean 4.36.0 formalization (26 named theorems, 0 `sorry`, 0 warnings under `-DwarningAsError=true`, 0 `native_decide`, 0 custom axioms).
- `src/exact_verifier.py`: AST-audited zero-float exact symbolic SymPy verifier (0 floating-point literals, 0 `float()` calls, 0 `numpy`/`scipy`).
- `src/gkls_numerics.py`: Deterministic full $(4\ell+2)$-dimensional dual-rail SSH Davies GKLS simulation suite, full $(4\ell+2)^2$ superoperator cross-check, explicit 4D benchmark, and vector PDF figure generator.
- `tests/`: Complete `pytest -W error` verification suite (9/9 tests).
- `figures/`: Vector PDF figures (`fig1_ssh_maintenance.pdf`, `fig2_spectral_and_4d.pdf`).
- `data/verification_results.json`: Exact reproduced diagnostics matching Section 10 of `paper.pdf`.

## Quick Reproduction

```bash
# 1. Standalone Lean 4.36.0 verification & axiom audit (0 sorry, 0 warnings, 0 custom axioms)
cd lean
lean -DwarningAsError=true -o SupportLeakageSSH.olean SupportLeakageSSH.lean
LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean
cd ..

# 2. AST-audited zero-float SymPy verifier + full GKLS numerics + pytest
python src/exact_verifier.py
python src/gkls_numerics.py
pytest -W error -v
```
