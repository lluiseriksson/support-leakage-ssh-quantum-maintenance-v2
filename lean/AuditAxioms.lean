import SupportLeakageSSH

/-!
  AuditAxioms.lean
  Verifies that every main theorem in `SupportLeakageSSH` depends ONLY on
  standard Lean 4 axioms (no `sorryAx`, no `Lean.ofReduceBool`, no custom axioms).
-/

#print axioms SupportLeakageSSH.matTr_mul_comm
#print axioms SupportLeakageSSH.tr_Q_comm_eq_zero
#print axioms SupportLeakageSSH.tr_Q_anticomm_eq_zero
#print axioms SupportLeakageSSH.tr_Q_dissipator_eq_hsNormSq
#print axioms SupportLeakageSSH.gkls_leakage_sum_rule
#print axioms SupportLeakageSSH.gkls_leakage_nonneg
#print axioms SupportLeakageSSH.gkls_leakage_zero_iff_invariant_support
#print axioms SupportLeakageSSH.ssh_zero_mode_kernel
#print axioms SupportLeakageSSH.geomSum_identity
#print axioms SupportLeakageSSH.wFar_bounds
#print axioms SupportLeakageSSH.wFar_sq_bounds
#print axioms SupportLeakageSSH.wFar_leakage_bounds
#print axioms SupportLeakageSSH.ssh_completeness_sum_rule
#print axioms SupportLeakageSSH.ssh_spectral_nonresonance
#print axioms SupportLeakageSSH.ssh_rail_disjoint_and_forward_pos
#print axioms SupportLeakageSSH.ssh_bulk_crossing_disjoint_zeta_le_third
#print axioms SupportLeakageSSH.energy_covariant_block_diagonal
#print axioms SupportLeakageSSH.jbulk_adj_jcross_incompatible
#print axioms SupportLeakageSSH.uniform_leakage_envelope
#print axioms SupportLeakageSSH.crossing_norm_ratio_bound
#print axioms SupportLeakageSSH.short_time_leakage_corridor
#print axioms SupportLeakageSSH.filter_quality_threshold
#print axioms SupportLeakageSSH.exactQLinOrdField
#print axioms SupportLeakageSSH.bench_4d_leaking_exact
#print axioms SupportLeakageSSH.bench_4d_hamiltonian_zero_leakage
#print axioms SupportLeakageSSH.bench_ssh_params_nonresonant
