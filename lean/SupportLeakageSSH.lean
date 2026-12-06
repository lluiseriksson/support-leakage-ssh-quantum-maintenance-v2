/-
  SupportLeakageSSH.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization for:
    "Support Leakage Makes Rapid Quantum Maintenance Singular:
     Soft Spectral Filters and Exponent Transmutation in Dual-Rail SSH Codes"
    (ARR-2026-2PYSR8HXMA8RD8RV v2)

  Author: Lluis Eriksson (Independent Researcher, Östersund, Sweden)
  License: MIT

  Verification guarantees:
    - Zero external dependencies (pure Lean 4.36.0 Init)
    - Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms
    - Compiles cleanly under `lean -DwarningAsError=true`

  Formalized results (all proved over an arbitrary linearly ordered field `α`,
  hence valid verbatim over ℝ and instantiated constructively on exact ℚ):
    Part 1: Finite-dimensional matrix algebra & exact GKLS support-crossing
            formula (Corollary 2.3): trace cyclicity, Hamiltonian vanishing,
            anticommutator vanishing, positive Hilbert-Schmidt sum rule,
            and sharp invariant-support equivalence.
    Part 2: Odd-SSH single-rail zero mode & remote-boundary weight bounds
            (Proposition 5.1 & Corollary 5.2): exact kernel equation, exact
            geometric normalization for arbitrary width ℓ ≥ 1, and two-sided
            bounds on w_far, w_far^2, and w_far(1 - w_far).
    Part 3: Spectral non-resonance, band separation, and exact block-diagonal
            invariance (Sections 4–6): exact band-gap bounds under δ > t₁ + t₂
            and δ > 2(t₁ + t₂), bulk-bulk vs. crossing disjointness for ζ ≤ 1/3,
            energy-difference block invariance P X Q = 0, and exact orthogonality
            J_bulk† J_cross = 0 for every ζ ∈ (0, 1).
    Part 4: Uniform soft-filter leakage bounds, crossing-norm ratio, fixed-time
            corridor, and exponent transmutation threshold (Theorem 6.1,
            Lemma 6.2, Lemma 7.1, Corollary 7.4).
    Part 5: Constructive ordered-field model on exact rationals (ℚ) and exact
            4D GKLS leaking vs. Hamiltonian-rotation witnesses (Section 10).
-/

namespace SupportLeakageSSH

/-! ## Section 0: Linearly Ordered Field Interface & Elementary Algebra -/

class LinOrdField (α : Type) extends Add α, Sub α, Mul α, Div α, Neg α, Zero α, One α, LE α, LT α where
  add_comm       : ∀ a b : α, a + b = b + a
  add_assoc      : ∀ a b c : α, (a + b) + c = a + (b + c)
  zero_add       : ∀ a : α, 0 + a = a
  add_neg_cancel : ∀ a : α, a + (-a) = 0
  sub_eq_add_neg : ∀ a b : α, a - b = a + (-b)
  mul_comm       : ∀ a b : α, a * b = b * a
  mul_assoc      : ∀ a b c : α, (a * b) * c = a * (b * c)
  one_mul        : ∀ a : α, 1 * a = a
  left_distrib   : ∀ a b c : α, a * (b + c) = a * b + a * c
  zero_ne_one    : (0 : α) ≠ 1
  mul_inv_cancel : ∀ a : α, a ≠ 0 → a * (1 / a) = 1
  div_eq_mul_inv : ∀ a b : α, a / b = a * (1 / b)
  le_refl        : ∀ a : α, a ≤ a
  le_trans       : ∀ {a b c : α}, a ≤ b → b ≤ c → a ≤ c
  le_antisymm    : ∀ {a b : α}, a ≤ b → b ≤ a → a = b
  le_total       : ∀ a b : α, a ≤ b ∨ b ≤ a
  lt_iff_le_ne   : ∀ a b : α, a < b ↔ a ≤ b ∧ a ≠ b
  add_le_add_l   : ∀ {a b : α} (c : α), a ≤ b → c + a ≤ c + b
  mul_nonneg     : ∀ {a b : α}, 0 ≤ a → 0 ≤ b → 0 ≤ a * b

section FieldLemmas

variable {α : Type} [LinOrdField α]

theorem add_zero (a : α) : a + 0 = a := by
  rw [LinOrdField.add_comm, LinOrdField.zero_add]

theorem mul_one (a : α) : a * 1 = a := by
  rw [LinOrdField.mul_comm, LinOrdField.one_mul]

theorem right_distrib (a b c : α) : (a + b) * c = a * c + b * c := by
  rw [LinOrdField.mul_comm, LinOrdField.left_distrib, LinOrdField.mul_comm c a, LinOrdField.mul_comm c b]

theorem neg_add_cancel (a : α) : (-a) + a = 0 := by
  rw [LinOrdField.add_comm, LinOrdField.add_neg_cancel]

theorem add_left_cancel {a b c : α} (h : c + a = c + b) : a = b := by
  have h1 : (-c) + (c + a) = (-c) + (c + b) := congrArg ((-c) + ·) h
  rw [← LinOrdField.add_assoc, ← LinOrdField.add_assoc, neg_add_cancel, LinOrdField.zero_add, LinOrdField.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : α} (h : a + c = b + c) : a = b := by
  rw [LinOrdField.add_comm a c, LinOrdField.add_comm b c] at h
  exact add_left_cancel h

theorem mul_zero (a : α) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← LinOrdField.left_distrib, add_zero, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : α) : 0 * a = 0 := by
  rw [LinOrdField.mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : α} (h : a + b = 0) : -a = b := by
  apply add_left_cancel (c := a)
  rw [LinOrdField.add_neg_cancel, h]

theorem neg_zero : -(0 : α) = 0 :=
  neg_eq_of_add_eq_zero (add_zero 0)

theorem neg_neg (a : α) : -(-a) = a :=
  neg_eq_of_add_eq_zero (neg_add_cancel a)

theorem neg_add (a b : α) : -(a + b) = (-a) + (-b) := by
  apply neg_eq_of_add_eq_zero
  calc (a + b) + ((-a) + (-b))
      = (a + (-a)) + (b + (-b)) := by
        rw [LinOrdField.add_assoc, ← LinOrdField.add_assoc b (-a) (-b),
            LinOrdField.add_comm b (-a), LinOrdField.add_assoc (-a) b (-b),
            ← LinOrdField.add_assoc]
    _ = 0 + 0 := by rw [LinOrdField.add_neg_cancel, LinOrdField.add_neg_cancel]
    _ = 0 := add_zero 0

theorem mul_neg (a b : α) : a * (-b) = -(a * b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← LinOrdField.left_distrib, LinOrdField.add_neg_cancel, mul_zero]

theorem neg_mul (a b : α) : (-a) * b = -(a * b) := by
  rw [LinOrdField.mul_comm, mul_neg, LinOrdField.mul_comm]

theorem neg_mul_neg (a b : α) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem sub_self (a : α) : a - a = 0 := by
  rw [LinOrdField.sub_eq_add_neg, LinOrdField.add_neg_cancel]

theorem sub_zero (a : α) : a - 0 = a := by
  rw [LinOrdField.sub_eq_add_neg, neg_zero, add_zero]

theorem zero_sub (a : α) : 0 - a = -a := by
  rw [LinOrdField.sub_eq_add_neg, LinOrdField.zero_add]

theorem sub_add_cancel (a b : α) : (a - b) + b = a := by
  rw [LinOrdField.sub_eq_add_neg, LinOrdField.add_assoc, neg_add_cancel, add_zero]

theorem add_sub_cancel (a b : α) : (a + b) - b = a := by
  rw [LinOrdField.sub_eq_add_neg, LinOrdField.add_assoc, LinOrdField.add_neg_cancel, add_zero]

theorem mul_sub (a b c : α) : a * (b - c) = a * b - a * c := by
  rw [LinOrdField.sub_eq_add_neg, LinOrdField.left_distrib, mul_neg, ← LinOrdField.sub_eq_add_neg]

theorem sub_mul (a b c : α) : (a - b) * c = a * c - b * c := by
  rw [LinOrdField.sub_eq_add_neg, right_distrib, neg_mul, ← LinOrdField.sub_eq_add_neg]

theorem neg_sub (a b : α) : -(a - b) = b - a := by
  rw [LinOrdField.sub_eq_add_neg, neg_add, neg_neg, LinOrdField.add_comm, ← LinOrdField.sub_eq_add_neg]

theorem add_le_add_r {a b : α} (c : α) (h : a ≤ b) : a + c ≤ b + c := by
  rw [LinOrdField.add_comm a c, LinOrdField.add_comm b c]
  exact LinOrdField.add_le_add_l c h

theorem add_le_add {a b c d : α} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  LinOrdField.le_trans (add_le_add_r c h1) (LinOrdField.add_le_add_l b h2)

theorem sub_nonneg_of_le {a b : α} (h : a ≤ b) : 0 ≤ b - a := by
  have h1 := add_le_add_r (-a) h
  rw [LinOrdField.add_neg_cancel, ← LinOrdField.sub_eq_add_neg] at h1
  exact h1

theorem le_of_sub_nonneg {a b : α} (h : 0 ≤ b - a) : a ≤ b := by
  have h1 := add_le_add_r a h
  rw [LinOrdField.zero_add, sub_add_cancel] at h1
  exact h1

theorem neg_le_neg {a b : α} (h : a ≤ b) : -b ≤ -a := by
  have h1 := sub_nonneg_of_le h
  have h2 := add_le_add_r (-b) h1
  rw [LinOrdField.zero_add, LinOrdField.sub_eq_add_neg, LinOrdField.add_comm b (-a),
      LinOrdField.add_assoc, LinOrdField.add_neg_cancel, add_zero] at h2
  exact h2

theorem le_of_lt {a b : α} (h : a < b) : a ≤ b :=
  ((LinOrdField.lt_iff_le_ne a b).mp h).1

theorem ne_of_lt {a b : α} (h : a < b) : a ≠ b :=
  ((LinOrdField.lt_iff_le_ne a b).mp h).2

theorem lt_of_le_of_ne {a b : α} (h1 : a ≤ b) (h2 : a ≠ b) : a < b :=
  (LinOrdField.lt_iff_le_ne a b).mpr ⟨h1, h2⟩

theorem lt_of_lt_of_le {a b c : α} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  refine lt_of_le_of_ne (LinOrdField.le_trans (le_of_lt h1) h2) ?_
  intro heq
  subst heq
  exact ne_of_lt h1 (LinOrdField.le_antisymm (le_of_lt h1) h2)

theorem lt_of_le_of_lt {a b c : α} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  refine lt_of_le_of_ne (LinOrdField.le_trans h1 (le_of_lt h2)) ?_
  intro heq
  subst heq
  exact ne_of_lt h2 (LinOrdField.le_antisymm (le_of_lt h2) h1)

theorem lt_trans {a b c : α} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_lt_of_le h1 (le_of_lt h2)

theorem lt_irrefl (a : α) : ¬(a < a) :=
  fun h => ne_of_lt h rfl

theorem not_le_of_lt {a b : α} (h : a < b) : ¬(b ≤ a) :=
  fun hba => ne_of_lt h (LinOrdField.le_antisymm (le_of_lt h) hba)

theorem add_lt_add_l {a b : α} (c : α) (h : a < b) : c + a < c + b := by
  refine lt_of_le_of_ne (LinOrdField.add_le_add_l c (le_of_lt h)) ?_
  intro heq
  exact ne_of_lt h (add_left_cancel heq)

theorem add_lt_add_r {a b : α} (c : α) (h : a < b) : a + c < b + c := by
  rw [LinOrdField.add_comm a c, LinOrdField.add_comm b c]
  exact add_lt_add_l c h

theorem add_lt_add {a b c d : α} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_r c h1) (add_lt_add_l b h2)

theorem sub_pos_of_lt {a b : α} (h : a < b) : 0 < b - a := by
  have h1 := add_lt_add_r (-a) h
  rw [LinOrdField.add_neg_cancel, ← LinOrdField.sub_eq_add_neg] at h1
  exact h1

theorem lt_of_sub_pos {a b : α} (h : 0 < b - a) : a < b := by
  have h1 := add_lt_add_r a h
  rw [LinOrdField.zero_add, sub_add_cancel] at h1
  exact h1

theorem sub_le_sub {a b c d : α} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [LinOrdField.sub_eq_add_neg, LinOrdField.sub_eq_add_neg]
  exact add_le_add h1 (neg_le_neg h2)

theorem mul_le_mul_of_nonneg_l {a b c : α} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have h1 := LinOrdField.mul_nonneg hc (sub_nonneg_of_le h)
  rw [mul_sub] at h1
  exact le_of_sub_nonneg h1

theorem mul_le_mul_of_nonneg_r {a b c : α} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [LinOrdField.mul_comm a c, LinOrdField.mul_comm b c]
  exact mul_le_mul_of_nonneg_l h hc

theorem mul_le_mul {a b c d : α} (h1 : a ≤ b) (h2 : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    a * c ≤ b * d :=
  LinOrdField.le_trans (mul_le_mul_of_nonneg_r h1 hc) (mul_le_mul_of_nonneg_l h2 hb)

theorem sq_nonneg (a : α) : 0 ≤ a * a := by
  cases LinOrdField.le_total 0 a with
  | inl h => exact LinOrdField.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ -a := by
      have h1 := sub_nonneg_of_le h
      rw [zero_sub] at h1
      exact h1
    rw [← neg_mul_neg]
    exact LinOrdField.mul_nonneg hneg hneg

theorem zero_lt_one : (0 : α) < 1 := by
  have h1 : (0 : α) ≤ 1 := by
    have h := sq_nonneg (1 : α)
    rw [mul_one] at h
    exact h
  exact lt_of_le_of_ne h1 LinOrdField.zero_ne_one

theorem mul_ne_zero {a b : α} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro hab
  have h1 : (1 / a) * (a * b) = 0 := by rw [hab, mul_zero]
  rw [← LinOrdField.mul_assoc, LinOrdField.mul_comm (1 / a) a, LinOrdField.mul_inv_cancel a ha,
      LinOrdField.one_mul] at h1
  exact hb h1

theorem mul_pos {a b : α} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  lt_of_le_of_ne (LinOrdField.mul_nonneg (le_of_lt ha) (le_of_lt hb))
    (Ne.symm (mul_ne_zero (Ne.symm (ne_of_lt ha)) (Ne.symm (ne_of_lt hb))))

theorem mul_lt_mul_of_pos_l {a b c : α} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  have h1 := mul_pos hc (sub_pos_of_lt h)
  rw [mul_sub] at h1
  exact lt_of_sub_pos h1

theorem mul_lt_mul_of_pos_r {a b c : α} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [LinOrdField.mul_comm a c, LinOrdField.mul_comm b c]
  exact mul_lt_mul_of_pos_l h hc

theorem inv_pos {a : α} (ha : 0 < a) : 0 < 1 / a := by
  cases LinOrdField.le_total (1 / a) 0 with
  | inl hle =>
    have hmul : a * (1 / a) ≤ a * 0 := mul_le_mul_of_nonneg_l hle (le_of_lt ha)
    rw [LinOrdField.mul_inv_cancel a (Ne.symm (ne_of_lt ha)), mul_zero] at hmul
    exact False.elim (not_le_of_lt zero_lt_one hmul)
  | inr hge =>
    refine lt_of_le_of_ne hge ?_
    intro h0
    have h1 := LinOrdField.mul_inv_cancel a (Ne.symm (ne_of_lt ha))
    rw [← h0, mul_zero] at h1
    exact LinOrdField.zero_ne_one h1

theorem div_nonneg {a b : α} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [LinOrdField.div_eq_mul_inv]
  exact LinOrdField.mul_nonneg ha (le_of_lt (inv_pos hb))

theorem div_pos {a b : α} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [LinOrdField.div_eq_mul_inv]
  exact mul_pos ha (inv_pos hb)

theorem div_mul_cancel {a b : α} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [LinOrdField.div_eq_mul_inv, LinOrdField.mul_assoc, LinOrdField.mul_comm (1 / b) b,
      LinOrdField.mul_inv_cancel b hb, mul_one]

theorem mul_div_cancel {a b : α} (hb : b ≠ 0) : (a * b) / b = a := by
  rw [LinOrdField.div_eq_mul_inv, LinOrdField.mul_assoc, LinOrdField.mul_inv_cancel b hb, mul_one]

theorem div_le_div_of_nonneg_r {a b c : α} (h : a ≤ b) (hc : 0 < c) : a / c ≤ b / c := by
  rw [LinOrdField.div_eq_mul_inv a c, LinOrdField.div_eq_mul_inv b c]
  exact mul_le_mul_of_nonneg_r h (le_of_lt (inv_pos hc))

theorem div_le_one_of_le {a b : α} (hab : a ≤ b) (hb : 0 < b) : a / b ≤ 1 := by
  have h := div_le_div_of_nonneg_r hab hb
  rw [LinOrdField.div_eq_mul_inv b b, LinOrdField.mul_inv_cancel b (Ne.symm (ne_of_lt hb))] at h
  exact h

theorem le_div_iff {a b c : α} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_r h (le_of_lt hc)
    rw [div_mul_cancel (Ne.symm (ne_of_lt hc))] at h1
    exact h1
  · intro h
    have h1 := div_le_div_of_nonneg_r h hc
    rw [mul_div_cancel (Ne.symm (ne_of_lt hc))] at h1
    exact h1

theorem div_le_iff {a b c : α} (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_r h (le_of_lt hc)
    rw [div_mul_cancel (Ne.symm (ne_of_lt hc))] at h1
    exact h1
  · intro h
    have h1 := div_le_div_of_nonneg_r h hc
    rw [mul_div_cancel (Ne.symm (ne_of_lt hc))] at h1
    exact h1

/-- Natural-number power in any `LinOrdField`. -/
def fpow (a : α) : Nat → α
  | 0 => 1
  | n + 1 => fpow a n * a

theorem fpow_zero (a : α) : fpow a 0 = 1 := rfl
theorem fpow_succ (a : α) (n : Nat) : fpow a (n + 1) = fpow a n * a := rfl

theorem fpow_one (a : α) : fpow a 1 = a := by
  simp [fpow, LinOrdField.one_mul]

theorem fpow_add (a : α) (m n : Nat) : fpow a (m + n) = fpow a m * fpow a n := by
  induction n with
  | zero => simp [fpow, mul_one]
  | succ k ih =>
    rw [Nat.add_succ, fpow_succ, ih, fpow_succ, LinOrdField.mul_assoc]

theorem fpow_mul_two (a : α) (n : Nat) : fpow (a * a) n = fpow a (2 * n) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [fpow_succ, ih, h2, fpow_succ, fpow_succ, LinOrdField.mul_assoc]

theorem fpow_pos {a : α} (ha : 0 < a) (n : Nat) : 0 < fpow a n := by
  induction n with
  | zero => exact zero_lt_one
  | succ k ih => exact mul_pos ih ha

theorem fpow_nonneg {a : α} (ha : 0 ≤ a) (n : Nat) : 0 ≤ fpow a n := by
  induction n with
  | zero => exact le_of_lt zero_lt_one
  | succ k ih => exact LinOrdField.mul_nonneg ih ha

theorem fpow_le_one {a : α} (h0 : 0 ≤ a) (h1 : a ≤ 1) (n : Nat) : fpow a n ≤ 1 := by
  induction n with
  | zero => exact LinOrdField.le_refl 1
  | succ k ih =>
    have h := mul_le_mul ih h1 h0 (le_of_lt zero_lt_one)
    rw [mul_one] at h
    exact h

theorem fpow_lt_one {a : α} (h0 : 0 ≤ a) (h1 : a < 1) : ∀ n : Nat, 0 < n → fpow a n < 1
  | 0, h => False.elim (Nat.lt_irrefl 0 h)
  | 1, _ => by rw [fpow_one]; exact h1
  | n + 2, _ => by
    have ih := fpow_lt_one h0 h1 (n + 1) (Nat.succ_pos n)
    have hstep : fpow a (n + 1) * a ≤ fpow a (n + 1) * 1 :=
      mul_le_mul_of_nonneg_l (le_of_lt h1) (fpow_nonneg h0 (n + 1))
    rw [mul_one] at hstep
    exact lt_of_le_of_lt hstep ih

theorem fpow_anti {a : α} (h0 : 0 ≤ a) (h1 : a ≤ 1) {m n : Nat} (hmn : m ≤ n) :
    fpow a n ≤ fpow a m := by
  have hk : n = m + (n - m) := by omega
  rw [hk, fpow_add]
  have h := mul_le_mul_of_nonneg_l (fpow_le_one h0 h1 (n - m)) (fpow_nonneg h0 m)
  rw [mul_one] at h
  exact h

/-- Finite sum over `Fin n`. -/
def finSum {n : Nat} (f : Fin n → α) : α :=
  match n with
  | 0 => 0
  | k + 1 => finSum (fun i : Fin k => f i.castSucc) + f (Fin.last k)

theorem finSum_zero (f : Fin 0 → α) : finSum f = 0 := rfl

theorem finSum_congr {n : Nat} {f g : Fin n → α} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem finSum_eq_zero {n : Nat} (f : Fin n → α) (h : ∀ i, f i = 0) :
    finSum f = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => h i.castSucc), h (Fin.last k), add_zero]

theorem finSum_add {n : Nat} (f g : Fin n → α) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => symm; exact add_zero 0
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    calc (finSum (fun i : Fin k => f i.castSucc) + finSum (fun i : Fin k => g i.castSucc))
          + (f (Fin.last k) + g (Fin.last k))
        = finSum (fun i : Fin k => f i.castSucc)
          + ((finSum (fun i : Fin k => g i.castSucc) + f (Fin.last k)) + g (Fin.last k)) := by
          rw [LinOrdField.add_assoc, ← LinOrdField.add_assoc (finSum (fun i : Fin k => g i.castSucc))]
      _ = finSum (fun i : Fin k => f i.castSucc)
          + ((f (Fin.last k) + finSum (fun i : Fin k => g i.castSucc)) + g (Fin.last k)) := by
          rw [LinOrdField.add_comm (finSum (fun i : Fin k => g i.castSucc)) (f (Fin.last k))]
      _ = (finSum (fun i : Fin k => f i.castSucc) + f (Fin.last k))
          + (finSum (fun i : Fin k => g i.castSucc) + g (Fin.last k)) := by
          rw [LinOrdField.add_assoc (f (Fin.last k)), ← LinOrdField.add_assoc]

theorem finSum_sub {n : Nat} (f g : Fin n → α) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  induction n with
  | zero => symm; exact sub_self 0
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [LinOrdField.sub_eq_add_neg (finSum (fun i : Fin k => f i.castSucc)),
        LinOrdField.sub_eq_add_neg (f (Fin.last k)),
        LinOrdField.sub_eq_add_neg (finSum (fun i : Fin k => f i.castSucc) + f (Fin.last k)),
        neg_add]
    calc (finSum (fun i : Fin k => f i.castSucc) + -finSum (fun i : Fin k => g i.castSucc))
          + (f (Fin.last k) + -g (Fin.last k))
        = finSum (fun i : Fin k => f i.castSucc)
          + ((-finSum (fun i : Fin k => g i.castSucc) + f (Fin.last k)) + -g (Fin.last k)) := by
          rw [LinOrdField.add_assoc, ← LinOrdField.add_assoc (-finSum (fun i : Fin k => g i.castSucc))]
      _ = finSum (fun i : Fin k => f i.castSucc)
          + ((f (Fin.last k) + -finSum (fun i : Fin k => g i.castSucc)) + -g (Fin.last k)) := by
          rw [LinOrdField.add_comm (-finSum (fun i : Fin k => g i.castSucc)) (f (Fin.last k))]
      _ = (finSum (fun i : Fin k => f i.castSucc) + f (Fin.last k))
          + (-finSum (fun i : Fin k => g i.castSucc) + -g (Fin.last k)) := by
          rw [LinOrdField.add_assoc (f (Fin.last k)), ← LinOrdField.add_assoc]

theorem finSum_mul_l {n : Nat} (c : α) (f : Fin n → α) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => symm; exact mul_zero c
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), ← LinOrdField.left_distrib]

theorem finSum_mul_r {n : Nat} (f : Fin n → α) (c : α) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => symm; exact zero_mul c
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), ← right_distrib]

theorem finSum_swap {m n : Nat} (f : Fin m → Fin n → α) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    symm
    exact finSum_eq_zero _ (fun _ => rfl)
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j), ← finSum_add]

theorem finSum_nonneg {n : Nat} (f : Fin n → α) (h : ∀ i, 0 ≤ f i) : 0 ≤ finSum f := by
  induction n with
  | zero => exact LinOrdField.le_refl 0
  | succ k ih =>
    simp only [finSum]
    have h1 := ih (fun i => f i.castSucc) (fun i => h i.castSucc)
    have h2 := h (Fin.last k)
    have h3 := add_le_add h1 h2
    rw [add_zero] at h3
    exact h3

theorem finSum_le_finSum {n : Nat} (f g : Fin n → α) (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  induction n with
  | zero => exact LinOrdField.le_refl 0
  | succ k ih =>
    simp only [finSum]
    exact add_le_add (ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc))
      (h (Fin.last k))

theorem finSum_eq_zero_iff_of_nonneg {n : Nat} (f : Fin n → α) (h : ∀ i, 0 ≤ f i) :
    finSum f = 0 ↔ ∀ i, f i = 0 := by
  constructor
  · intro hsum
    induction n with
    | zero => intro i; exact Fin.elim0 i
    | succ k ih =>
      simp only [finSum] at hsum
      have hpre : 0 ≤ finSum (fun i : Fin k => f i.castSucc) :=
        finSum_nonneg _ (fun i => h i.castSucc)
      have hlast : 0 ≤ f (Fin.last k) := h (Fin.last k)
      have hpre_le : finSum (fun i : Fin k => f i.castSucc) ≤ 0 := by
        have hle := add_le_add (LinOrdField.le_refl (finSum (fun i : Fin k => f i.castSucc))) hlast
        rw [add_zero, hsum] at hle
        exact hle
      have hpre0 : finSum (fun i : Fin k => f i.castSucc) = 0 :=
        LinOrdField.le_antisymm hpre_le hpre
      have hlast0 : f (Fin.last k) = 0 := by
        rw [hpre0, LinOrdField.zero_add] at hsum
        exact hsum
      intro i
      by_cases hi : i.val < k
      · have heq : i = (⟨i.val, hi⟩ : Fin k).castSucc := by
          apply Fin.ext; rfl
        rw [heq]
        exact ih (fun j => f j.castSucc) (fun j => h j.castSucc) hpre0 ⟨i.val, hi⟩
      · have heq : i = Fin.last k := by
          apply Fin.ext; simp [Fin.last]; omega
        rw [heq]
        exact hlast0
  · exact finSum_eq_zero f

/-- List sum in any `LinOrdField`. -/
def listSum : List α → α
  | [] => 0
  | x :: xs => x + listSum xs

theorem listSum_nonneg : ∀ {l : List α}, (∀ x ∈ l, 0 ≤ x) → 0 ≤ listSum l
  | [], _ => LinOrdField.le_refl 0
  | x :: xs, h => by
    have hx : 0 ≤ x := h x (List.mem_cons_self ..)
    have hxs : 0 ≤ listSum xs := listSum_nonneg (fun y hy => h y (List.mem_cons_of_mem x hy))
    have hsum := add_le_add hx hxs
    rw [add_zero] at hsum
    exact hsum

theorem listSum_eq_zero_iff_of_nonneg : ∀ {l : List α}, (∀ x ∈ l, 0 ≤ x) →
    (listSum l = 0 ↔ ∀ x ∈ l, x = 0)
  | [], _ => ⟨fun _ _ hx => False.elim (List.not_mem_nil hx), fun _ => rfl⟩
  | x :: xs, h => by
    have hx : 0 ≤ x := h x (List.mem_cons_self ..)
    have hxs : 0 ≤ listSum xs := listSum_nonneg (fun y hy => h y (List.mem_cons_of_mem x hy))
    constructor
    · intro hsum
      simp only [listSum] at hsum
      have hx_le : x ≤ 0 := by
        have hle := add_le_add (LinOrdField.le_refl x) hxs
        rw [add_zero, hsum] at hle
        exact hle
      have hx0 : x = 0 := LinOrdField.le_antisymm hx_le hx
      have hxs0 : listSum xs = 0 := by
        rw [hx0, LinOrdField.zero_add] at hsum
        exact hsum
      have hall := (listSum_eq_zero_iff_of_nonneg (fun y hy => h y (List.mem_cons_of_mem x hy))).mp hxs0
      intro y hy
      cases hy with
      | head => exact hx0
      | tail _ hy' => exact hall y hy'
    · intro hall
      simp only [listSum]
      have hx0 : x = 0 := hall x (List.mem_cons_self ..)
      have hxs0 : listSum xs = 0 :=
        (listSum_eq_zero_iff_of_nonneg (fun y hy => h y (List.mem_cons_of_mem x hy))).mpr
          (fun y hy => hall y (List.mem_cons_of_mem x hy))
      rw [hx0, hxs0, add_zero]

/-! ## Section 1: Finite-Dimensional Matrices & Exact GKLS Support-Crossing Formula (Corollary 2.3) -/

abbrev Mat (α : Type) (n : Nat) := Fin n → Fin n → α

def matZero {n : Nat} : Mat α n := fun _ _ => 0

def matAdd {n : Nat} (A B : Mat α n) : Mat α n := fun i j => A i j + B i j

def matSub {n : Nat} (A B : Mat α n) : Mat α n := fun i j => A i j - B i j

def matSmul {n : Nat} (c : α) (A : Mat α n) : Mat α n := fun i j => c * A i j

def matMul {n : Nat} (A B : Mat α n) : Mat α n :=
  fun i j => finSum (fun k => A i k * B k j)

def matTrans {n : Nat} (A : Mat α n) : Mat α n := fun i j => A j i

def matTr {n : Nat} (A : Mat α n) : α := finSum (fun i => A i i)

def hsNormSq {n : Nat} (A : Mat α n) : α :=
  finSum (fun i => finSum (fun j => A i j * A i j))

theorem matMul_assoc {n : Nat} (A B C : Mat α n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  calc finSum (fun k => finSum (fun m => A i m * B m k) * C k j)
      = finSum (fun k => finSum (fun m => (A i m * B m k) * C k j)) := by
        apply finSum_congr; intro k; rw [← finSum_mul_r]
    _ = finSum (fun m => finSum (fun k => (A i m * B m k) * C k j)) := finSum_swap _
    _ = finSum (fun m => finSum (fun k => A i m * (B m k * C k j))) := by
        apply finSum_congr; intro m; apply finSum_congr; intro k; rw [LinOrdField.mul_assoc]
    _ = finSum (fun m => A i m * finSum (fun k => B m k * C k j)) := by
        apply finSum_congr; intro m; rw [finSum_mul_l]

theorem matMul_zero_r {n : Nat} (A : Mat α n) : matMul A matZero = matZero := by
  funext i j
  simp only [matMul, matZero]
  exact finSum_eq_zero _ (fun k => mul_zero (A i k))

theorem matMul_zero_l {n : Nat} (A : Mat α n) : matMul matZero A = matZero := by
  funext i j
  simp only [matMul, matZero]
  exact finSum_eq_zero _ (fun k => zero_mul (A k j))

theorem matMul_add_l {n : Nat} (A B C : Mat α n) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j
  simp only [matMul, matAdd]
  calc finSum (fun k => A i k * (B k j + C k j))
      = finSum (fun k => A i k * B k j + A i k * C k j) := by
        apply finSum_congr; intro k; exact LinOrdField.left_distrib _ _ _
    _ = finSum (fun k => A i k * B k j) + finSum (fun k => A i k * C k j) := finSum_add _ _

theorem matMul_sub_l {n : Nat} (A B C : Mat α n) :
    matMul A (matSub B C) = matSub (matMul A B) (matMul A C) := by
  funext i j
  simp only [matMul, matSub]
  calc finSum (fun k => A i k * (B k j - C k j))
      = finSum (fun k => A i k * B k j - A i k * C k j) := by
        apply finSum_congr; intro k; exact mul_sub _ _ _
    _ = finSum (fun k => A i k * B k j) - finSum (fun k => A i k * C k j) := finSum_sub _ _

theorem matMul_smul_r {n : Nat} (c : α) (A B : Mat α n) :
    matMul A (matSmul c B) = matSmul c (matMul A B) := by
  funext i j
  simp only [matMul, matSmul]
  calc finSum (fun k => A i k * (c * B k j))
      = finSum (fun k => c * (A i k * B k j)) := by
        apply finSum_congr; intro k
        rw [← LinOrdField.mul_assoc, LinOrdField.mul_comm (A i k) c, LinOrdField.mul_assoc]
    _ = c * finSum (fun k => A i k * B k j) := finSum_mul_l c _

theorem matTr_zero {n : Nat} : matTr (matZero (α := α) (n := n)) = 0 :=
  finSum_eq_zero _ (fun _ => rfl)

theorem matTr_add {n : Nat} (A B : Mat α n) : matTr (matAdd A B) = matTr A + matTr B :=
  finSum_add _ _

theorem matTr_sub {n : Nat} (A B : Mat α n) : matTr (matSub A B) = matTr A - matTr B :=
  finSum_sub _ _

theorem matTr_smul {n : Nat} (c : α) (A : Mat α n) : matTr (matSmul c A) = c * matTr A :=
  finSum_mul_l c _

/-- Theorem 1 (Trace cyclicity in arbitrary dimension `n`). -/
theorem matTr_mul_comm {n : Nat} (A B : Mat α n) :
    matTr (matMul A B) = matTr (matMul B A) := by
  simp only [matTr, matMul]
  calc finSum (fun i => finSum (fun k => A i k * B k i))
      = finSum (fun k => finSum (fun i => A i k * B k i)) := finSum_swap _
    _ = finSum (fun k => finSum (fun i => B k i * A i k)) := by
        apply finSum_congr; intro k; apply finSum_congr; intro i; exact LinOrdField.mul_comm _ _

theorem matTrans_mul {n : Nat} (A B : Mat α n) :
    matTrans (matMul A B) = matMul (matTrans B) (matTrans A) := by
  funext i j
  simp only [matTrans, matMul]
  apply finSum_congr; intro k
  exact LinOrdField.mul_comm _ _

/-- Hilbert-Schmidt identity `Tr(A A^T) = ‖A‖_2^2`. -/
theorem matTr_mul_trans_eq_hsNormSq {n : Nat} (A : Mat α n) :
    matTr (matMul A (matTrans A)) = hsNormSq A := by
  simp only [matTr, matMul, matTrans, hsNormSq]

theorem hsNormSq_nonneg {n : Nat} (A : Mat α n) : 0 ≤ hsNormSq A :=
  finSum_nonneg _ (fun i => finSum_nonneg _ (fun j => sq_nonneg (A i j)))

theorem hsNormSq_eq_zero_iff {n : Nat} (A : Mat α n) :
    hsNormSq A = 0 ↔ A = matZero := by
  constructor
  · intro h
    have hrow := (finSum_eq_zero_iff_of_nonneg _ (fun i =>
      finSum_nonneg _ (fun j => sq_nonneg (A i j)))).mp h
    funext i j
    have hent := (finSum_eq_zero_iff_of_nonneg _ (fun j' => sq_nonneg (A i j'))).mp (hrow i) j
    cases LinOrdField.le_total (A i j) 0 with
    | inl hle =>
      by_cases hz : A i j = 0
      · exact hz
      · exact False.elim (mul_ne_zero hz hz hent)
    | inr hge =>
      by_cases hz : A i j = 0
      · exact hz
      · exact False.elim (mul_ne_zero hz hz hent)
  · intro h
    rw [h]
    exact finSum_eq_zero _ (fun _ => finSum_eq_zero _ (fun _ => mul_zero 0))

/-- Commutator `[K, ρ] = K ρ - ρ K` and GKLS dissipator `D[L](ρ) = L ρ L^T - (1/2)(L^T L ρ + ρ L^T L)`. -/
def matComm {n : Nat} (K rho : Mat α n) : Mat α n :=
  matSub (matMul K rho) (matMul rho K)

def gklsDissipator {n : Nat} (L rho : Mat α n) : Mat α n :=
  let half : α := 1 / (1 + 1)
  let LtL := matMul (matTrans L) L
  matSub (matMul (matMul L rho) (matTrans L))
    (matSmul half (matAdd (matMul LtL rho) (matMul rho LtL)))

/-- Full GKLS generator with coherent commutator and finite list of jump channels `(γ_j, L_j)`. -/
def gklsGen {n : Nat} (K : Mat α n) (jumps : List (α × Mat α n)) (rho : Mat α n) : Mat α n :=
  let rec sumDissip : List (α × Mat α n) → Mat α n
    | [] => matZero
    | (g, L) :: rest => matAdd (matSmul g (gklsDissipator L rho)) (sumDissip rest)
  matAdd (matComm K rho) (sumDissip jumps)

/-- Theorem 2 (Hamiltonian vanishing under orthogonal complement projector `Q`: `Tr(Q [K, ρ]) = 0`). -/
theorem tr_Q_comm_eq_zero {n : Nat} (Q K rho : Mat α n)
    (hQl : matMul Q rho = matZero) (hQr : matMul rho Q = matZero) :
    matTr (matMul Q (matComm K rho)) = 0 := by
  simp only [matComm]
  rw [matMul_sub_l, matTr_sub]
  have h1 : matTr (matMul Q (matMul K rho)) = 0 := by
    rw [← matMul_assoc, matTr_mul_comm, ← matMul_assoc, hQr, matMul_zero_l, matTr_zero]
  have h2 : matTr (matMul Q (matMul rho K)) = 0 := by
    rw [← matMul_assoc, hQl, matMul_zero_l, matTr_zero]
  rw [h1, h2, sub_self]

/-- Theorem 3 (Anticommutator vanishing: `Tr(Q {L^T L, ρ}) = 0`). -/
theorem tr_Q_anticomm_eq_zero {n : Nat} (Q A rho : Mat α n)
    (hQl : matMul Q rho = matZero) (hQr : matMul rho Q = matZero) :
    matTr (matMul Q (matAdd (matMul A rho) (matMul rho A))) = 0 := by
  rw [matMul_add_l, matTr_add]
  have h1 : matTr (matMul Q (matMul A rho)) = 0 := by
    rw [← matMul_assoc, matTr_mul_comm, ← matMul_assoc, hQr, matMul_zero_l, matTr_zero]
  have h2 : matTr (matMul Q (matMul rho A)) = 0 := by
    rw [← matMul_assoc, hQl, matMul_zero_l, matTr_zero]
  rw [h1, h2, add_zero]

/-- Theorem 4 (Single-channel GKLS support-crossing formula):
    For any symmetric idempotent `Q` (`Q^2 = Q`, `Q^T = Q`) annihilating `ρ` (`Q ρ = ρ Q = 0`)
    and any factorization `ρ = R R^T`, `Tr(Q D[L](ρ)) = ‖Q L R‖_2^2`. -/
theorem tr_Q_dissipator_eq_hsNormSq {n : Nat} (Q L R : Mat α n)
    (hQidem : matMul Q Q = Q) (hQsym : matTrans Q = Q)
    (hQl : matMul Q (matMul R (matTrans R)) = matZero)
    (hQr : matMul (matMul R (matTrans R)) Q = matZero) :
    matTr (matMul Q (gklsDissipator L (matMul R (matTrans R)))) =
      hsNormSq (matMul Q (matMul L R)) := by
  let rho := matMul R (matTrans R)
  simp only [gklsDissipator]
  rw [matMul_sub_l, matTr_sub, matMul_smul_r, matTr_smul,
      tr_Q_anticomm_eq_zero Q (matMul (matTrans L) L) rho hQl hQr, mul_zero, sub_zero]
  -- Reduce Tr(Q L R R^T L^T) = Tr((Q L R)(Q L R)^T) using Q^2 = Q, Q^T = Q, and cyclicity
  rw [← matTr_mul_trans_eq_hsNormSq]
  rw [matTrans_mul, matTrans_mul, hQsym]
  calc matTr (matMul Q (matMul (matMul L (matMul R (matTrans R))) (matTrans L)))
      = matTr (matMul (matMul Q Q) (matMul (matMul L (matMul R (matTrans R))) (matTrans L))) := by
        rw [hQidem]
    _ = matTr (matMul Q (matMul (matMul (matMul L (matMul R (matTrans R))) (matTrans L)) Q)) := by
        rw [matMul_assoc, matTr_mul_comm Q _, matMul_assoc, matMul_assoc, matMul_assoc]
    _ = matTr (matMul (matMul Q (matMul L R)) (matMul (matMul (matTrans R) (matTrans L)) Q)) := by
        simp only [matMul_assoc]

/-- Theorem 5 (Corollary 2.3 — Multi-channel exact GKLS support-leakage sum rule). -/
theorem gkls_leakage_sum_rule {n : Nat} (Q K R : Mat α n) (jumps : List (α × Mat α n))
    (hQidem : matMul Q Q = Q) (hQsym : matTrans Q = Q)
    (hQl : matMul Q (matMul R (matTrans R)) = matZero)
    (hQr : matMul (matMul R (matTrans R)) Q = matZero) :
    matTr (matMul Q (gklsGen K jumps (matMul R (matTrans R)))) =
      listSum (jumps.map (fun jl => jl.1 * hsNormSq (matMul Q (matMul jl.2 R)))) := by
  unfold gklsGen
  rw [matMul_add_l, matTr_add, tr_Q_comm_eq_zero Q K (matMul R (matTrans R)) hQl hQr,
      LinOrdField.zero_add]
  induction jumps with
  | nil =>
    simp only [gklsGen.sumDissip, List.map_nil, listSum, matMul_zero_r, matTr_zero]
  | cons hd tl ih =>
    rcases hd with ⟨g, L⟩
    simp only [gklsGen.sumDissip, List.map_cons, listSum]
    rw [matMul_add_l, matTr_add, matMul_smul_r, matTr_smul,
        tr_Q_dissipator_eq_hsNormSq Q L R hQidem hQsym hQl hQr, ih]

/-- Theorem 6 (Non-negativity of outward support-leakage rate `a_L(ρ) ≥ 0`). -/
theorem gkls_leakage_nonneg {n : Nat} (Q K R : Mat α n) (jumps : List (α × Mat α n))
    (hQidem : matMul Q Q = Q) (hQsym : matTrans Q = Q)
    (hQl : matMul Q (matMul R (matTrans R)) = matZero)
    (hQr : matMul (matMul R (matTrans R)) Q = matZero)
    (hrates : ∀ jl ∈ jumps, 0 ≤ jl.1) :
    0 ≤ matTr (matMul Q (gklsGen K jumps (matMul R (matTrans R)))) := by
  rw [gkls_leakage_sum_rule Q K R jumps hQidem hQsym hQl hQr]
  apply listSum_nonneg
  intro x hx
  rcases List.mem_map.mp hx with ⟨jl, hmem, rfl⟩
  exact LinOrdField.mul_nonneg (hrates jl hmem) (hsNormSq_nonneg _)

/-- Theorem 7 (Corollary 2.3 — Sharp invariant-support equivalence for faithful-on-P state):
    If `R` is right-invertible on `P` (`R * Rinv = P`), then `a_L(ρ) = 0` if and only if
    every active channel (`γ_j > 0`) satisfies `Q L_j P = 0`. -/
theorem gkls_leakage_zero_iff_invariant_support {n : Nat}
    (P Q K R Rinv : Mat α n) (jumps : List (α × Mat α n))
    (hQidem : matMul Q Q = Q) (hQsym : matTrans Q = Q)
    (hQl : matMul Q (matMul R (matTrans R)) = matZero)
    (hQr : matMul (matMul R (matTrans R)) Q = matZero)
    (hRinv : matMul R Rinv = P) (hPR : matMul P R = R)
    (hrates : ∀ jl ∈ jumps, 0 ≤ jl.1) :
    matTr (matMul Q (gklsGen K jumps (matMul R (matTrans R)))) = 0 ↔
      ∀ jl ∈ jumps, 0 < jl.1 → matMul Q (matMul jl.2 P) = matZero := by
  rw [gkls_leakage_sum_rule Q K R jumps hQidem hQsym hQl hQr]
  have hnonneg : ∀ x ∈ jumps.map (fun jl => jl.1 * hsNormSq (matMul Q (matMul jl.2 R))), 0 ≤ x := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨jl, hmem, rfl⟩
    exact LinOrdField.mul_nonneg (hrates jl hmem) (hsNormSq_nonneg _)
  rw [listSum_eq_zero_iff_of_nonneg hnonneg]
  constructor
  · intro hall jl hmem hpos
    have h0 := hall _ (List.mem_map.mpr ⟨jl, hmem, rfl⟩)
    have hhs : hsNormSq (matMul Q (matMul jl.2 R)) = 0 := by
      by_cases hq : hsNormSq (matMul Q (matMul jl.2 R)) = 0
      · exact hq
      · exact False.elim (mul_ne_zero (Ne.symm (ne_of_lt hpos)) hq h0)
    have hQLR : matMul Q (matMul jl.2 R) = matZero := (hsNormSq_eq_zero_iff _).mp hhs
    calc matMul Q (matMul jl.2 P)
        = matMul Q (matMul jl.2 (matMul R Rinv)) := by rw [hRinv]
      _ = matMul (matMul Q (matMul jl.2 R)) Rinv := by simp only [matMul_assoc]
      _ = matMul matZero Rinv := by rw [hQLR]
      _ = matZero := matMul_zero_l Rinv
  · intro hinv x hx
    rcases List.mem_map.mp hx with ⟨jl, hmem, rfl⟩
    have hg := hrates jl hmem
    by_cases hgz : jl.1 = 0
    · rw [hgz, zero_mul]
    · have hpos : 0 < jl.1 := lt_of_le_of_ne hg (Ne.symm hgz)
      have hQLP := hinv jl hmem hpos
      have hQLR : matMul Q (matMul jl.2 R) = matZero := by
        calc matMul Q (matMul jl.2 R)
            = matMul Q (matMul jl.2 (matMul P R)) := by rw [hPR]
          _ = matMul (matMul Q (matMul jl.2 P)) R := by simp only [matMul_assoc]
          _ = matMul matZero R := by rw [hQLP]
          _ = matZero := matMul_zero_l R
      rw [(hsNormSq_eq_zero_iff _).mpr hQLR, mul_zero]

/-! ## Section 2: Odd-SSH Exact Zero Mode, Normalization & Weight Bounds (Prop. 5.1 & Cor. 5.2) -/

/-- Exact unnormalized odd-SSH zero-mode amplitude `ψ_j = (-ζ)^j`. -/
def sshPsi (zeta : α) (j : Nat) : α := fpow (-zeta) j

/-- Theorem 8 (Exact odd-SSH zero-mode kernel equation):
    For every bond `j` and hoppings `t₁, t₂` with `t₂ ≠ 0` and `ζ = t₁ / t₂`,
    `t₁ ψ_j + t₂ ψ_{j+1} = 0`. -/
theorem ssh_zero_mode_kernel (t1 t2 : α) (ht2 : t2 ≠ 0) (j : Nat) :
    t1 * sshPsi (t1 / t2) j + t2 * sshPsi (t1 / t2) (j + 1) = 0 := by
  simp only [sshPsi, fpow_succ]
  calc t1 * fpow (-(t1 / t2)) j + t2 * (fpow (-(t1 / t2)) j * (-(t1 / t2)))
      = fpow (-(t1 / t2)) j * (t1 + t2 * (-(t1 / t2))) := by
        rw [LinOrdField.mul_comm t1, LinOrdField.mul_comm t2 (fpow _ j * _),
            LinOrdField.mul_assoc, LinOrdField.mul_comm (-(t1 / t2)) t2,
            ← LinOrdField.left_distrib]
    _ = fpow (-(t1 / t2)) j * (t1 + (-t1)) := by
        rw [mul_neg, LinOrdField.mul_comm t2 (t1 / t2), div_mul_cancel ht2]
    _ = fpow (-(t1 / t2)) j * 0 := by rw [LinOrdField.add_neg_cancel]
    _ = 0 := mul_zero _

/-- Exact geometric sum `∑_{j=0}^{ℓ} r^j`. -/
def geomSum (r : α) : Nat → α
  | 0 => 1
  | n + 1 => geomSum r n + fpow r (n + 1)

/-- Theorem 9 (Exact geometric normalization identity for arbitrary width `ℓ`):
    `(1 - r) * ∑_{j=0}^{ℓ} r^j = 1 - r^{ℓ+1}`. -/
theorem geomSum_identity (r : α) (ell : Nat) :
    (1 - r) * geomSum r ell = 1 - fpow r (ell + 1) := by
  induction ell with
  | zero =>
    simp only [geomSum, mul_one]
    rw [Nat.zero_add, fpow_one]
  | succ k ih =>
    simp only [geomSum]
    rw [LinOrdField.left_distrib, ih, sub_mul, LinOrdField.one_mul,
        LinOrdField.mul_comm r (fpow r (k + 1)), ← fpow_succ]
    rw [LinOrdField.sub_eq_add_neg, LinOrdField.sub_eq_add_neg, LinOrdField.sub_eq_add_neg,
        LinOrdField.add_assoc, ← LinOrdField.add_assoc (-fpow r (k + 1)),
        neg_add_cancel, LinOrdField.zero_add]

/-- Exact remote-boundary weight `w_far(ζ, ℓ) = (1 - ζ²) ζ^{2ℓ} / (1 - ζ^{2ℓ+2})`. -/
def wFar (zeta : α) (ell : Nat) : α :=
  ((1 - zeta * zeta) * fpow (zeta * zeta) ell) / (1 - fpow (zeta * zeta) (ell + 1))

theorem one_sub_zsq_pos {zeta : α} (h0 : 0 < zeta) (h1 : zeta < 1) :
    0 < 1 - zeta * zeta := by
  have hz2 : zeta * zeta < 1 := by
    have hle : zeta * zeta ≤ zeta * 1 := mul_le_mul_of_nonneg_l (le_of_lt h1) (le_of_lt h0)
    rw [mul_one] at hle
    exact lt_of_le_of_lt hle h1
  exact sub_pos_of_lt hz2

theorem one_sub_zsq_pow_pos {zeta : α} (h0 : 0 < zeta) (h1 : zeta < 1) (ell : Nat) :
    0 < 1 - fpow (zeta * zeta) (ell + 1) := by
  have hz2_0 : 0 ≤ zeta * zeta := sq_nonneg zeta
  have hz2_1 : zeta * zeta < 1 := by
    have hle : zeta * zeta ≤ zeta * 1 := mul_le_mul_of_nonneg_l (le_of_lt h1) (le_of_lt h0)
    rw [mul_one] at hle
    exact lt_of_le_of_lt hle h1
  exact sub_pos_of_lt (fpow_lt_one hz2_0 hz2_1 (ell + 1) (Nat.succ_pos ell))

/-- Theorem 10 (Corollary 5.2 — Exact two-sided remote-boundary weight bounds for all `ℓ ≥ 0`):
    `(1 - ζ²) ζ^{2ℓ} ≤ w_far(ζ, ℓ) ≤ ζ^{2ℓ}`. -/
theorem wFar_bounds {zeta : α} (h0 : 0 < zeta) (h1 : zeta < 1) (ell : Nat) :
    (1 - zeta * zeta) * fpow (zeta * zeta) ell ≤ wFar zeta ell ∧
      wFar zeta ell ≤ fpow (zeta * zeta) ell := by
  have hden_pos : 0 < 1 - fpow (zeta * zeta) (ell + 1) := one_sub_zsq_pow_pos h0 h1 ell
  have hden_le1 : 1 - fpow (zeta * zeta) (ell + 1) ≤ 1 := by
    have hnn : 0 ≤ fpow (zeta * zeta) (ell + 1) := fpow_nonneg (sq_nonneg zeta) (ell + 1)
    have h := sub_le_sub (LinOrdField.le_refl (1 : α)) hnn
    rw [sub_zero] at h
    exact h
  have hnum_nn : 0 ≤ (1 - zeta * zeta) * fpow (zeta * zeta) ell :=
    LinOrdField.mul_nonneg (le_of_lt (one_sub_zsq_pos h0 h1)) (fpow_nonneg (sq_nonneg zeta) ell)
  constructor
  · -- Lower bound: numerator ≤ numerator / den  iff  numerator * den ≤ numerator
    unfold wFar
    rw [le_div_iff hden_pos]
    have h := mul_le_mul_of_nonneg_l hden_le1 hnum_nn
    rw [mul_one] at h
    exact h
  · -- Upper bound: (1 - z^2) z^{2l} / (1 - z^{2l+2}) ≤ z^{2l}
    -- iff (1 - z^2) z^{2l} ≤ z^{2l} (1 - z^{2l+2})
    -- iff z^{2l} (z^{2l+2} - z^2) ≤ 0, true since z^{2l+2} = z^{2l} * z^2 ≤ z^2
    unfold wFar
    rw [div_le_iff hden_pos]
    have hz2_0 : 0 ≤ zeta * zeta := sq_nonneg zeta
    have hz2_le1 : zeta * zeta ≤ 1 := le_of_lt (by
      have hle : zeta * zeta ≤ zeta * 1 := mul_le_mul_of_nonneg_l (le_of_lt h1) (le_of_lt h0)
      rw [mul_one] at hle; exact lt_of_le_of_lt hle h1)
    have hpow_le : fpow (zeta * zeta) (ell + 1) ≤ zeta * zeta := by
      have h := fpow_anti hz2_0 hz2_le1 (Nat.succ_le_succ (Nat.zero_le ell))
      rw [fpow_one] at h
      exact h
    have hsub : 1 - zeta * zeta ≤ 1 - fpow (zeta * zeta) (ell + 1) :=
      sub_le_sub (LinOrdField.le_refl 1) hpow_le
    rw [LinOrdField.mul_comm (fpow (zeta * zeta) ell) (1 - fpow (zeta * zeta) (ell + 1))]
    exact mul_le_mul_of_nonneg_r hsub (fpow_nonneg hz2_0 ell)

/-- Theorem 11 (Corollary 5.2 — Exact logical-weight bounds `w_far² = Θ(ζ^{4ℓ})`):
    `(1 - ζ²)² ζ^{4ℓ} ≤ w_far(ζ, ℓ)² ≤ ζ^{4ℓ}`. -/
theorem wFar_sq_bounds {zeta : α} (h0 : 0 < zeta) (h1 : zeta < 1) (ell : Nat) :
    ((1 - zeta * zeta) * (1 - zeta * zeta)) * fpow (zeta * zeta) (2 * ell) ≤
        wFar zeta ell * wFar zeta ell ∧
      wFar zeta ell * wFar zeta ell ≤ fpow (zeta * zeta) (2 * ell) := by
  have ⟨hlo, hhi⟩ := wFar_bounds h0 h1 ell
  have hlo_nn : 0 ≤ (1 - zeta * zeta) * fpow (zeta * zeta) ell :=
    LinOrdField.mul_nonneg (le_of_lt (one_sub_zsq_pos h0 h1)) (fpow_nonneg (sq_nonneg zeta) ell)
  have hw_nn : 0 ≤ wFar zeta ell := LinOrdField.le_trans hlo_nn hlo
  have h2l : fpow (zeta * zeta) (2 * ell) = fpow (zeta * zeta) ell * fpow (zeta * zeta) ell := by
    have h : 2 * ell = ell + ell := by omega
    rw [h, fpow_add]
  constructor
  · have h := mul_le_mul hlo hlo hlo_nn hw_nn
    rw [h2l]
    have hrearr :
        ((1 - zeta * zeta) * (1 - zeta * zeta)) *
          (fpow (zeta * zeta) ell * fpow (zeta * zeta) ell) =
        ((1 - zeta * zeta) * fpow (zeta * zeta) ell) *
          ((1 - zeta * zeta) * fpow (zeta * zeta) ell) := by
      let u := 1 - zeta * zeta
      let v := fpow (zeta * zeta) ell
      calc (u * u) * (v * v)
          = u * (u * (v * v)) := LinOrdField.mul_assoc u u (v * v)
        _ = u * ((u * v) * v) := by rw [← LinOrdField.mul_assoc u v v]
        _ = u * ((v * u) * v) := by rw [LinOrdField.mul_comm u v]
        _ = u * (v * (u * v)) := by rw [LinOrdField.mul_assoc v u v]
        _ = (u * v) * (u * v) := (LinOrdField.mul_assoc u v (u * v)).symm
    rw [hrearr]
    exact h
  · rw [h2l]
    exact mul_le_mul hhi hhi hw_nn (fpow_nonneg (sq_nonneg zeta) ell)

/-- Theorem 12 (Corollary 5.2 — Exact zero-to-bulk leakage weight bounds for all `ℓ ≥ 1`):
    `(1 - ζ²)² ζ^{2ℓ} ≤ w_far(ζ, ℓ) (1 - w_far(ζ, ℓ)) ≤ ζ^{2ℓ}`. -/
theorem wFar_leakage_bounds {zeta : α} (h0 : 0 < zeta) (h1 : zeta < 1) {ell : Nat} (hell : 1 ≤ ell) :
    ((1 - zeta * zeta) * (1 - zeta * zeta)) * fpow (zeta * zeta) ell ≤
        wFar zeta ell * (1 - wFar zeta ell) ∧
      wFar zeta ell * (1 - wFar zeta ell) ≤ fpow (zeta * zeta) ell := by
  have ⟨hlo, hhi⟩ := wFar_bounds h0 h1 ell
  have hz2_0 : 0 ≤ zeta * zeta := sq_nonneg zeta
  have hz2_le1 : zeta * zeta ≤ 1 := le_of_lt (by
    have hle : zeta * zeta ≤ zeta * 1 := mul_le_mul_of_nonneg_l (le_of_lt h1) (le_of_lt h0)
    rw [mul_one] at hle; exact lt_of_le_of_lt hle h1)
  have hpow_le_z2 : fpow (zeta * zeta) ell ≤ zeta * zeta := by
    have h := fpow_anti hz2_0 hz2_le1 hell
    rw [fpow_one] at h
    exact h
  have hw_le_z2 : wFar zeta ell ≤ zeta * zeta := LinOrdField.le_trans hhi hpow_le_z2
  have h1_sub_w_lo : 1 - zeta * zeta ≤ 1 - wFar zeta ell :=
    sub_le_sub (LinOrdField.le_refl 1) hw_le_z2
  have hlo_nn : 0 ≤ (1 - zeta * zeta) * fpow (zeta * zeta) ell :=
    LinOrdField.mul_nonneg (le_of_lt (one_sub_zsq_pos h0 h1)) (fpow_nonneg hz2_0 ell)
  have hw_nn : 0 ≤ wFar zeta ell := LinOrdField.le_trans hlo_nn hlo
  have h1_sub_w_le1 : 1 - wFar zeta ell ≤ 1 := by
    have h := sub_le_sub (LinOrdField.le_refl (1 : α)) hw_nn
    rw [sub_zero] at h
    exact h
  have h1_sub_w_nn : 0 ≤ 1 - wFar zeta ell :=
    LinOrdField.le_trans (le_of_lt (one_sub_zsq_pos h0 h1)) h1_sub_w_lo
  constructor
  · have h := mul_le_mul hlo h1_sub_w_lo (le_of_lt (one_sub_zsq_pos h0 h1)) hw_nn
    have hrearr :
        ((1 - zeta * zeta) * (1 - zeta * zeta)) * fpow (zeta * zeta) ell =
        ((1 - zeta * zeta) * fpow (zeta * zeta) ell) * (1 - zeta * zeta) := by
      let u := 1 - zeta * zeta
      let v := fpow (zeta * zeta) ell
      calc (u * u) * v
          = u * (u * v) := LinOrdField.mul_assoc u u v
        _ = u * (v * u) := by rw [LinOrdField.mul_comm u v]
        _ = (u * v) * u := (LinOrdField.mul_assoc u v u).symm
    rw [hrearr]
    exact h
  · have h := mul_le_mul hhi h1_sub_w_le1 h1_sub_w_nn (fpow_nonneg hz2_0 ell)
    rw [mul_one] at h
    exact h

/-- Theorem 13 (Proposition 5.1 — Abstract completeness sum rule):
    If `∑_k u_k = 1 - w_x`, then `w_x * ∑_k u_k = w_x (1 - w_x)` and
    `w_x² + w_x * ∑_k u_k = w_x`. -/
theorem ssh_completeness_sum_rule {m : Nat} (wx : α) (u : Fin m → α)
    (hcomp : finSum u = 1 - wx) :
    finSum (fun k => wx * u k) = wx * (1 - wx) ∧
      wx * wx + finSum (fun k => wx * u k) = wx := by
  have h1 : finSum (fun k => wx * u k) = wx * (1 - wx) := by
    rw [finSum_mul_l, hcomp]
  refine ⟨h1, ?_⟩
  rw [h1, mul_sub, mul_one, LinOrdField.add_comm, sub_add_cancel]

/-! ## Section 3: Spectral Non-Resonance, Band Separation & Direct-Sum Invariance (Sections 4–6) -/

/-- Theorem 14 (Exact logical vs. zero-to-bulk spectral non-resonance under `δ > t₁ + t₂`):
    Whenever `0 < t₁ < t₂`, `δ > t₁ + t₂`, and `t₂ - t₁ ≤ s ≤ t₁ + t₂`,
    NONE of the six logical-bulk energy differences `{±s, δ ± s, -δ ± s}` lies in `{0, +δ, -δ}`,
    and every zero-to-bulk Bohr frequency stays at distance at least `t₂ - t₁ > 0` from `{+δ, -δ}`. -/
theorem ssh_spectral_nonresonance {t1 t2 delta s : α}
    (ht12 : t1 < t2) (hdelta : t1 + t2 < delta)
    (hs_lo : t2 - t1 ≤ s) (hs_hi : s ≤ t1 + t2) :
    let gap := t2 - t1
    (0 < gap) ∧
    (0 < s ∧ s < delta) ∧
    (0 < delta - s ∧ delta - s ≤ delta - gap) ∧
    (delta + gap ≤ delta + s) ∧
    (-delta + gap ≤ -delta + s ∧ -delta + s < 0) ∧
    (-delta - s ≤ -delta - gap) := by
  have hgap : 0 < t2 - t1 := sub_pos_of_lt ht12
  have hs_pos : 0 < s := lt_of_lt_of_le hgap hs_lo
  have hs_lt_d : s < delta := lt_of_le_of_lt hs_hi hdelta
  have hd_sub_s_pos : 0 < delta - s := sub_pos_of_lt hs_lt_d
  have hd_sub_s_hi : delta - s ≤ delta - (t2 - t1) := sub_le_sub (LinOrdField.le_refl delta) hs_lo
  have hd_add_s_lo : delta + (t2 - t1) ≤ delta + s := LinOrdField.add_le_add_l delta hs_lo
  have hneg_lo : -delta + (t2 - t1) ≤ -delta + s := LinOrdField.add_le_add_l (-delta) hs_lo
  have hneg_hi : -delta + s < 0 := by
    have h := add_lt_add_l (-delta) hs_lt_d
    rw [neg_add_cancel] at h
    exact h
  have hneg_sub : -delta - s ≤ -delta - (t2 - t1) := sub_le_sub (LinOrdField.le_refl (-delta)) hs_lo
  exact ⟨hgap, ⟨hs_pos, hs_lt_d⟩, ⟨hd_sub_s_pos, hd_sub_s_hi⟩, hd_add_s_lo,
    ⟨hneg_lo, hneg_hi⟩, hneg_sub⟩

/-- Theorem 15 (Strict forward/reverse separation & full rail disjointness under `δ > 2(t₁ + t₂)`):
    Every forward bulk-to-bulk Bohr frequency `δ + σ' s' - σ s` (`σ, σ' ∈ {±1}`) is strictly positive,
    and every rail-0 single-particle energy `Δ₀ + σ s` is strictly below every rail-1 energy `Δ₁ + σ' s'`. -/
theorem ssh_rail_disjoint_and_forward_pos {t1 t2 Delta0 Delta1 s s' : α}
    (hdelta : (t1 + t2) + (t1 + t2) < Delta1 - Delta0)
    (hs_hi : s ≤ t1 + t2) (hs'_hi : s' ≤ t1 + t2) :
    let delta := Delta1 - Delta0
    (0 < delta - s' - s) ∧ (Delta0 + s < Delta1 - s') := by
  have hsum : s + s' ≤ (t1 + t2) + (t1 + t2) := add_le_add hs_hi hs'_hi
  have hlt : s + s' < Delta1 - Delta0 := lt_of_le_of_lt hsum hdelta
  have h1 : 0 < (Delta1 - Delta0) - s' - s := by
    have hp := sub_pos_of_lt hlt
    have heq : (Delta1 - Delta0) - (s + s') = (Delta1 - Delta0) - s' - s := by
      rw [LinOrdField.sub_eq_add_neg (Delta1 - Delta0) (s + s'),
          LinOrdField.sub_eq_add_neg (Delta1 - Delta0) s',
          LinOrdField.sub_eq_add_neg ((Delta1 - Delta0) + -s') s,
          neg_add, LinOrdField.add_comm (-s) (-s'), ← LinOrdField.add_assoc]
    rw [← heq]
    exact hp
  have h2 : Delta0 + s < Delta1 - s' := by
    apply lt_of_sub_pos
    have heq : (Delta1 - s') - (Delta0 + s) = (Delta1 - Delta0) - s' - s := by
      rw [LinOrdField.sub_eq_add_neg, LinOrdField.sub_eq_add_neg, LinOrdField.sub_eq_add_neg,
          LinOrdField.sub_eq_add_neg, LinOrdField.sub_eq_add_neg, neg_add]
      calc (Delta1 + -s') + (-Delta0 + -s)
          = Delta1 + ((-s' + -Delta0) + -s) := by
            rw [LinOrdField.add_assoc, ← LinOrdField.add_assoc (-s')]
        _ = Delta1 + ((-Delta0 + -s') + -s) := by
            rw [LinOrdField.add_comm (-s') (-Delta0)]
        _ = ((Delta1 + -Delta0) + -s') + -s := by
            rw [← LinOrdField.add_assoc, ← LinOrdField.add_assoc]
    rw [heq]
    exact h1
  exact ⟨h1, h2⟩

/-- Theorem 16 (Exact bulk-bulk vs. zero-to-bulk non-overlap for `ζ ≤ 1/3`, i.e., `3 t₁ ≤ t₂`):
    For any `s₁, s₂, s₃ ∈ (t₂ - t₁, t₂ + t₁)`, both `s₁ - s₂ < s₃` and `s₃ < s₁ + s₂` hold strictly,
    so bulk-to-bulk and zero-to-bulk Bohr frequencies are strictly disjoint. -/
theorem ssh_bulk_crossing_disjoint_zeta_le_third {t1 t2 s1 s2 s3 : α}
    (h3 : (t1 + t1) + t1 ≤ t2)
    (hs1_lo : t2 - t1 < s1) (hs1_hi : s1 < t2 + t1)
    (hs2_lo : t2 - t1 < s2)
    (hs3_lo : t2 - t1 < s3) (hs3_hi : s3 < t2 + t1) :
    s1 - s2 < s3 ∧ s3 < s1 + s2 := by
  have h2t1_le : t1 + t1 ≤ t2 - t1 := by
    have h := add_le_add_r (-t1) h3
    rw [LinOrdField.add_assoc, LinOrdField.add_neg_cancel, add_zero, ← LinOrdField.sub_eq_add_neg] at h
    exact h
  have hsum_ge : t2 + t1 ≤ (t2 - t1) + (t2 - t1) := by
    have h := add_le_add (LinOrdField.le_refl t2) h2t1_le
    -- t2 + (t1 + t1) ≤ t2 + (t2 - t1), subtract t1 from both sides
    have hsub := add_le_add_r (-t1) h
    have hlhs : (t2 + (t1 + t1)) + (-t1) = t2 + t1 := by
      rw [LinOrdField.add_assoc, LinOrdField.add_assoc, LinOrdField.add_neg_cancel, add_zero]
    have hrhs : (t2 + (t2 - t1)) + (-t1) = (t2 - t1) + (t2 - t1) := by
      rw [LinOrdField.add_assoc, LinOrdField.add_comm (t2 - t1) (-t1), ← LinOrdField.add_assoc,
          ← LinOrdField.sub_eq_add_neg]
    rw [hlhs, hrhs] at hsub
    exact hsub
  constructor
  · -- s1 - s2 < (t2 + t1) - (t2 - t1) = t1 + t1 ≤ t2 - t1 < s3
    have hdiff : s1 - s2 < t1 + t1 := by
      have h1 := add_lt_add hs1_hi (lt_of_sub_pos (by
        have h := sub_pos_of_lt hs2_lo
        have heq : (-(t2 - t1)) - (-s2) = s2 - (t2 - t1) := by
          rw [LinOrdField.sub_eq_add_neg, neg_neg, LinOrdField.add_comm, ← LinOrdField.sub_eq_add_neg]
        rw [heq]; exact h))
      have heq1 : s1 + (-s2) = s1 - s2 := (LinOrdField.sub_eq_add_neg s1 s2).symm
      have heq2 : (t2 + t1) + (-(t2 - t1)) = t1 + t1 := by
        calc (t2 + t1) + (-(t2 - t1))
            = (t2 + t1) + (t1 - t2) := by rw [neg_sub]
          _ = (t2 + t1) + (t1 + -t2) := by rw [LinOrdField.sub_eq_add_neg]
          _ = (t1 + t2) + (-t2 + t1) := by rw [LinOrdField.add_comm t2 t1, LinOrdField.add_comm t1 (-t2)]
          _ = t1 + (t2 + (-t2 + t1)) := LinOrdField.add_assoc t1 t2 (-t2 + t1)
          _ = t1 + ((t2 + -t2) + t1) := by rw [← LinOrdField.add_assoc t2 (-t2) t1]
          _ = t1 + (0 + t1) := by rw [LinOrdField.add_neg_cancel]
          _ = t1 + t1 := by rw [LinOrdField.zero_add]
      rw [heq1, heq2] at h1
      exact h1
    exact lt_trans (lt_of_lt_of_le hdiff h2t1_le) hs3_lo
  · -- s3 < t2 + t1 ≤ (t2 - t1) + (t2 - t1) < s1 + s2
    exact lt_trans (lt_of_lt_of_le hs3_hi hsum_ge) (add_lt_add hs1_lo hs2_lo)

/-- Theorem 17 (Energy-difference block invariance & exact `J_bulk† J_cross = 0` orthogonality):
    (a) If an operator `X` in an energy eigenbasis has support only on energy differences in
        `{0, +δ, -δ}`, and no logical-bulk pair `(i, j)` has `E_i - E_j ∈ {0, +δ, -δ}`,
        then every logical-bulk matrix element `X i j` vanishes identically.
    (b) If a zero-to-bulk transition `E_out - E_zero = ω` and a bulk-to-bulk transition
        `E_out - E_bulk = ω` share the same output eigenstate and Bohr frequency `ω`,
        then `E_bulk = E_zero`, contradicting `E_bulk ≠ E_zero` (`s_k > 0`). -/
theorem energy_covariant_block_diagonal {n : Nat} (E : Fin n → α) (delta : α)
    (isLog : Fin n → Prop) (X : Mat α n)
    (hcov : ∀ i j, X i j ≠ 0 → E i - E j = 0 ∨ E i - E j = delta ∨ E i - E j = -delta)
    (hnonres : ∀ i j, isLog i → ¬isLog j →
      E i - E j ≠ 0 ∧ E i - E j ≠ delta ∧ E i - E j ≠ -delta) :
    ∀ i j, isLog i → ¬isLog j → X i j = 0 := by
  intro i j hi hj
  by_cases h0 : X i j = 0
  · exact h0
  · have hcases := hcov i j h0
    have ⟨hn0, hnd, hnnd⟩ := hnonres i j hi hj
    rcases hcases with h1 | h2 | h3
    · exact False.elim (hn0 h1)
    · exact False.elim (hnd h2)
    · exact False.elim (hnnd h3)

theorem jbulk_adj_jcross_incompatible (E_out E_zero E_bulk omega : α)
    (hcross : E_out - E_zero = omega) (hbulk : E_out - E_bulk = omega)
    (hne : E_bulk ≠ E_zero) : False := by
  have heq : E_out - E_zero = E_out - E_bulk := hcross.trans hbulk.symm
  rw [LinOrdField.sub_eq_add_neg, LinOrdField.sub_eq_add_neg] at heq
  have hneg := add_left_cancel heq
  have heq2 : E_zero = E_bulk := by
    have h := congrArg (fun x => -x) hneg
    rw [neg_neg, neg_neg] at h
    exact h
  exact hne heq2.symm

/-! ## Section 4: Uniform Soft-Filter Leakage Envelope, Crossing Ratio, Corridor & Threshold -/

/-- Theorem 18 (Theorem 6.1 — Uniform two-sided microscopic leakage envelope):
    For any logical populations `p₀, p₁ ≥ 0` with `p₀ + p₁ = 1`, spectral envelope
    `g_- ε ≤ G_{rk} ≤ g_+ ε`, and bulk weights summing to `1 - w_x`, the total outward
    leakage rate satisfies `g_- ε w_x (1 - w_x) ≤ a ≤ g_+ ε w_x (1 - w_x)`. -/
theorem uniform_leakage_envelope {m : Nat} (p0 p1 gmin gplus eps wx : α)
    (u0 u1 G0 G1 : Fin m → α)
    (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hp : p0 + p1 = 1)
    (hwx : 0 ≤ wx)
    (hu0 : ∀ k, 0 ≤ u0 k) (hu1 : ∀ k, 0 ≤ u1 k)
    (hcomp0 : finSum u0 = 1 - wx) (hcomp1 : finSum u1 = 1 - wx)
    (hG0_lo : ∀ k, gmin * eps ≤ G0 k) (hG0_hi : ∀ k, G0 k ≤ gplus * eps)
    (hG1_lo : ∀ k, gmin * eps ≤ G1 k) (hG1_hi : ∀ k, G1 k ≤ gplus * eps) :
    let a := p0 * finSum (fun k => G0 k * (wx * u0 k)) +
             p1 * finSum (fun k => G1 k * (wx * u1 k))
    (gmin * eps) * (wx * (1 - wx)) ≤ a ∧ a ≤ (gplus * eps) * (wx * (1 - wx)) := by
  have h0_lo : (gmin * eps) * (wx * (1 - wx)) ≤ finSum (fun k => G0 k * (wx * u0 k)) := by
    rw [← (ssh_completeness_sum_rule wx u0 hcomp0).1, ← finSum_mul_l]
    exact finSum_le_finSum _ _ (fun k =>
      mul_le_mul_of_nonneg_r (hG0_lo k) (LinOrdField.mul_nonneg hwx (hu0 k)))
  have h0_hi : finSum (fun k => G0 k * (wx * u0 k)) ≤ (gplus * eps) * (wx * (1 - wx)) := by
    rw [← (ssh_completeness_sum_rule wx u0 hcomp0).1, ← finSum_mul_l]
    exact finSum_le_finSum _ _ (fun k =>
      mul_le_mul_of_nonneg_r (hG0_hi k) (LinOrdField.mul_nonneg hwx (hu0 k)))
  have h1_lo : (gmin * eps) * (wx * (1 - wx)) ≤ finSum (fun k => G1 k * (wx * u1 k)) := by
    rw [← (ssh_completeness_sum_rule wx u1 hcomp1).1, ← finSum_mul_l]
    exact finSum_le_finSum _ _ (fun k =>
      mul_le_mul_of_nonneg_r (hG1_lo k) (LinOrdField.mul_nonneg hwx (hu1 k)))
  have h1_hi : finSum (fun k => G1 k * (wx * u1 k)) ≤ (gplus * eps) * (wx * (1 - wx)) := by
    rw [← (ssh_completeness_sum_rule wx u1 hcomp1).1, ← finSum_mul_l]
    exact finSum_le_finSum _ _ (fun k =>
      mul_le_mul_of_nonneg_r (hG1_hi k) (LinOrdField.mul_nonneg hwx (hu1 k)))
  constructor
  · have h := add_le_add (mul_le_mul_of_nonneg_l h0_lo hp0) (mul_le_mul_of_nonneg_l h1_lo hp1)
    rw [← right_distrib, hp, LinOrdField.one_mul] at h
    exact h
  · have h := add_le_add (mul_le_mul_of_nonneg_l h0_hi hp0) (mul_le_mul_of_nonneg_l h1_hi hp1)
    rw [← right_distrib, hp, LinOrdField.one_mul] at h
    exact h

/-- Theorem 19 (Lemma 6.2 — Crossing-norm to leakage-rate ratio bound):
    With `C_c = (8 * g_+) / g_-` and `g_- ε w_x (1 - w_x) ≤ a`,
    `8 g_+ ε w_x (1 - w_x) ≤ C_c * a`. -/
theorem crossing_norm_ratio_bound {gmin gplus eps w a eight : α}
    (hgmin : 0 < gmin) (hgplus : 0 ≤ gplus) (heeight : 0 ≤ eight)
    (hlo : (gmin * eps) * w ≤ a) :
    (eight * gplus) * (eps * w) ≤ ((eight * gplus) / gmin) * a := by
  have hcoef : 0 ≤ (eight * gplus) / gmin :=
    div_nonneg (LinOrdField.mul_nonneg heeight hgplus) hgmin
  have h := mul_le_mul_of_nonneg_l hlo hcoef
  have hlhs : ((eight * gplus) / gmin) * ((gmin * eps) * w) = (eight * gplus) * (eps * w) := by
    calc ((eight * gplus) / gmin) * ((gmin * eps) * w)
        = (((eight * gplus) / gmin) * gmin) * (eps * w) := by
          rw [LinOrdField.mul_assoc gmin eps w, LinOrdField.mul_assoc]
      _ = (eight * gplus) * (eps * w) := by
          rw [div_mul_cancel (Ne.symm (ne_of_lt hgmin))]
  rw [hlhs] at h
  exact h

/-- Theorem 20 (Lemma 7.1 — Explicit short-time fixed-latency leakage corridor):
    If `a ≥ 0`, `0 < τ`, `C_c M_* τ ≤ 1`, and `|q - τ a| ≤ (1/2) C_c M_* a τ²`, then
    `(1/2) τ a ≤ q ≤ (3/2) τ a`. -/
theorem short_time_leakage_corridor {a tau Cc M q : α}
    (ha : 0 ≤ a) (htau : 0 ≤ tau) (hCM : (Cc * M) * tau ≤ 1)
    (hlo : tau * a - (1 / (1 + 1)) * ((Cc * M) * (a * (tau * tau))) ≤ q)
    (hhi : q ≤ tau * a + (1 / (1 + 1)) * ((Cc * M) * (a * (tau * tau)))) :
    (1 / (1 + 1)) * (tau * a) ≤ q ∧ q ≤ (1 + 1 / (1 + 1)) * (tau * a) := by
  have h2pos : (0 : α) < 1 + 1 := by
    have h := add_lt_add (zero_lt_one (α := α)) (zero_lt_one (α := α))
    rw [add_zero] at h
    exact h
  have hhalf_pos : (0 : α) < 1 / (1 + 1) := inv_pos h2pos
  have hrem_le : (Cc * M) * (a * (tau * tau)) ≤ tau * a := by
    have heq : (Cc * M) * (a * (tau * tau)) = ((Cc * M) * tau) * (tau * a) := by
      calc (Cc * M) * (a * (tau * tau))
          = (Cc * M) * ((tau * tau) * a) := by rw [LinOrdField.mul_comm a (tau * tau)]
        _ = (Cc * M) * (tau * (tau * a)) := by rw [LinOrdField.mul_assoc tau tau a]
        _ = ((Cc * M) * tau) * (tau * a) := (LinOrdField.mul_assoc (Cc * M) tau (tau * a)).symm
    rw [heq]
    have h := mul_le_mul_of_nonneg_r hCM (LinOrdField.mul_nonneg htau ha)
    rw [LinOrdField.one_mul] at h
    exact h
  have hhalf_rem : (1 / (1 + 1)) * ((Cc * M) * (a * (tau * tau))) ≤ (1 / (1 + 1)) * (tau * a) :=
    mul_le_mul_of_nonneg_l hrem_le (le_of_lt hhalf_pos)
  let half : α := 1 / (1 + 1)
  have h1sub : (1 : α) - half = half := by
    have hsum : half + half = (1 : α) := by
      calc half + half
          = 1 * half + 1 * half := by rw [LinOrdField.one_mul]
        _ = (1 + 1) * half := (right_distrib 1 1 half).symm
        _ = 1 := LinOrdField.mul_inv_cancel (1 + 1) (Ne.symm (ne_of_lt h2pos))
    calc (1 : α) - half
        = (half + half) - half := by rw [hsum]
      _ = half := add_sub_cancel half half
  constructor
  · have h1 : half * (tau * a) = tau * a - half * (tau * a) := by
      calc half * (tau * a)
          = ((1 : α) - half) * (tau * a) := by rw [h1sub]
        _ = 1 * (tau * a) - half * (tau * a) := sub_mul 1 half (tau * a)
        _ = tau * a - half * (tau * a) := by rw [LinOrdField.one_mul]
    change half * (tau * a) ≤ q
    rw [h1]
    exact LinOrdField.le_trans (sub_le_sub (LinOrdField.le_refl (tau * a)) hhalf_rem) hlo
  · have h2 : (1 + half) * (tau * a) = tau * a + half * (tau * a) := by
      rw [right_distrib, LinOrdField.one_mul]
    change q ≤ (1 + half) * (tau * a)
    rw [h2]
    exact LinOrdField.le_trans hhi (LinOrdField.add_le_add_l (tau * a) hhalf_rem)

/-- Exact minimum of two elements in a `LinOrdField` (constructive via decidable order). -/
def fmin [DecidableRel (LE.le (α := α))] (x y : α) : α :=
  if x ≤ y then x else y

/-- Theorem 21 (Theorem 7.3 & Corollary 7.4 — Soft-filter exponent transmutation threshold):
    For `m > 0`, `q ≥ 0`, let `r_eff = min(4m, 2m + q)`.
    (a) Ideal exponent `4m` survives iff `q ≥ 2m`.
    (b) Soft tail strictly degrades exponent (`r_eff = 2m + q < 4m`) iff `q < 2m`.
    (c) For a width-independent soft floor (`q = 0`), `r_eff = 2m` (exact factor-of-two halving). -/
theorem filter_quality_threshold [DecidableRel (LE.le (α := α))] {m q : α} (hm : 0 < m) :
    let two_m := m + m
    let four_m := two_m + two_m
    (fmin four_m (two_m + q) = four_m ↔ two_m ≤ q) ∧
    (fmin four_m (two_m + q) < four_m ↔ q < two_m) ∧
    (fmin four_m (two_m + 0) = two_m) := by
  have h2m_pos : 0 < m + m := by
    have h := add_lt_add hm hm; rw [add_zero] at h; exact h
  have h4m_gt_2m : m + m < (m + m) + (m + m) := by
    have h := add_lt_add_l (m + m) h2m_pos; rw [add_zero] at h; exact h
  refine ⟨?_, ?_, ?_⟩
  · -- (a) fmin (4m) (2m + q) = 4m ↔ 2m ≤ q
    constructor
    · intro h
      unfold fmin at h
      split at h
      · rename_i hle
        have hsub := LinOrdField.add_le_add_l (-(m + m)) hle
        rw [← LinOrdField.add_assoc (-(m + m)) (m + m) (m + m),
            ← LinOrdField.add_assoc (-(m + m)) (m + m) q,
            neg_add_cancel, LinOrdField.zero_add, LinOrdField.zero_add] at hsub
        exact hsub
      · have hq : q = m + m := add_left_cancel h
        rw [hq]
        exact LinOrdField.le_refl _
    · intro hq
      unfold fmin
      have hle : (m + m) + (m + m) ≤ (m + m) + q := LinOrdField.add_le_add_l (m + m) hq
      simp [hle]
  · -- (b) fmin (4m) (2m + q) < 4m ↔ q < 2m
    constructor
    · intro h
      unfold fmin at h
      split at h
      · exact False.elim (lt_irrefl _ h)
      · have hsub := add_lt_add_l (-(m + m)) h
        rw [← LinOrdField.add_assoc (-(m + m)) (m + m) q,
            ← LinOrdField.add_assoc (-(m + m)) (m + m) (m + m),
            neg_add_cancel, LinOrdField.zero_add, LinOrdField.zero_add] at hsub
        exact hsub
    · intro hq
      unfold fmin
      have hlt : (m + m) + q < (m + m) + (m + m) := add_lt_add_l (m + m) hq
      have hnle : ¬((m + m) + (m + m) ≤ (m + m) + q) := not_le_of_lt hlt
      simp [hnle, hlt]
  · -- (c) q = 0 gives exact halving: min(4m, 2m) = 2m
    unfold fmin
    rw [add_zero]
    have hnle : ¬((m + m) + (m + m) ≤ m + m) := not_le_of_lt h4m_gt_2m
    simp [hnle]

end FieldLemmas

/-! ## Section 5: Constructive Ordered-Field Model on Exact Rationals & 4D GKLS Witness -/

/-- Exact rational numbers constructed directly from `Int × {d : Int // 0 < d}` modulo
    cross-multiplication, ensuring zero external dependencies and zero custom axioms. -/
structure RawQ where
  num : Int
  den : Int
  den_pos : 0 < den

def RawQ.equiv (a b : RawQ) : Prop := a.num * b.den = b.num * a.den

theorem RawQ.equiv_refl (a : RawQ) : RawQ.equiv a a := rfl
theorem RawQ.equiv_symm {a b : RawQ} (h : RawQ.equiv a b) : RawQ.equiv b a := h.symm
theorem RawQ.equiv_trans {a b c : RawQ} (h1 : RawQ.equiv a b) (h2 : RawQ.equiv b c) :
    RawQ.equiv a c := by
  unfold RawQ.equiv at *
  have hbne : b.den ≠ 0 := by have := b.den_pos; omega
  have hmul : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by
    calc (a.num * c.den) * b.den
        = (a.num * b.den) * c.den := by rw [Int.mul_assoc, Int.mul_comm c.den b.den, ← Int.mul_assoc]
      _ = (b.num * a.den) * c.den := by rw [h1]
      _ = (b.num * c.den) * a.den := by rw [Int.mul_assoc, Int.mul_comm a.den c.den, ← Int.mul_assoc]
      _ = (c.num * b.den) * a.den := by rw [h2]
      _ = (c.num * a.den) * b.den := by rw [Int.mul_assoc, Int.mul_comm b.den a.den, ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hbne hmul

instance rawQSetoid : Setoid RawQ where
  r := RawQ.equiv
  iseqv := ⟨RawQ.equiv_refl, RawQ.equiv_symm, RawQ.equiv_trans⟩

abbrev ExactQ := Quotient rawQSetoid

def mkQ (n d : Int) (hd : 0 < d) : ExactQ := Quotient.mk rawQSetoid ⟨n, d, hd⟩

def rawAdd (a b : RawQ) : RawQ :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def rawNeg (a : RawQ) : RawQ := ⟨-a.num, a.den, a.den_pos⟩

def rawMul (a b : RawQ) : RawQ :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def rawInv (a : RawQ) : RawQ :=
  if h : 0 < a.num then ⟨a.den, a.num, h⟩
  else if h' : a.num < 0 then ⟨-a.den, -a.num, by omega⟩
  else ⟨0, 1, by omega⟩

def rawLe (a b : RawQ) : Prop := a.num * b.den ≤ b.num * a.den

private theorem rawAdd_wd {a a' b b' : RawQ} (ha : a ≈ a') (hb : b ≈ b') :
    rawAdd a b ≈ rawAdd a' b' := by
  show (a.num * b.den + b.num * a.den) * (a'.den * b'.den) =
       (a'.num * b'.den + b'.num * a'.den) * (a.den * b.den)
  have ha' : a.num * a'.den = a'.num * a.den := ha
  have hb' : b.num * b'.den = b'.num * b.den := hb
  rw [Int.add_mul, Int.add_mul]
  have t1 : (a.num * b.den) * (a'.den * b'.den) = (a'.num * b'.den) * (a.den * b.den) := by
    calc (a.num * b.den) * (a'.den * b'.den)
        = (a.num * a'.den) * (b.den * b'.den) := by
          rw [Int.mul_assoc, ← Int.mul_assoc b.den a'.den, Int.mul_comm b.den a'.den,
              Int.mul_assoc a'.den b.den, ← Int.mul_assoc]
      _ = (a'.num * a.den) * (b.den * b'.den) := by rw [ha']
      _ = (a'.num * b'.den) * (a.den * b.den) := by
          rw [Int.mul_assoc, Int.mul_comm b.den b'.den, ← Int.mul_assoc a.den b'.den,
              Int.mul_comm a.den b'.den, Int.mul_assoc b'.den a.den, ← Int.mul_assoc]
  have t2 : (b.num * a.den) * (a'.den * b'.den) = (b'.num * a'.den) * (a.den * b.den) := by
    calc (b.num * a.den) * (a'.den * b'.den)
        = (b.num * b'.den) * (a.den * a'.den) := by
          rw [Int.mul_assoc, Int.mul_comm a'.den b'.den, ← Int.mul_assoc a.den b'.den,
              Int.mul_comm a.den b'.den, Int.mul_assoc b'.den a.den, ← Int.mul_assoc]
      _ = (b'.num * b.den) * (a.den * a'.den) := by rw [hb']
      _ = (b'.num * a'.den) * (a.den * b.den) := by
          rw [Int.mul_assoc, Int.mul_comm a.den a'.den, ← Int.mul_assoc b.den a'.den,
              Int.mul_comm b.den a'.den, Int.mul_assoc a'.den b.den, ← Int.mul_assoc,
              Int.mul_comm b.den a.den]
  rw [t1, t2]

private theorem rawNeg_wd {a a' : RawQ} (ha : a ≈ a') : rawNeg a ≈ rawNeg a' := by
  show (-a.num) * a'.den = (-a'.num) * a.den
  have ha' : a.num * a'.den = a'.num * a.den := ha
  rw [Int.neg_mul, Int.neg_mul, ha']

private theorem rawMul_wd {a a' b b' : RawQ} (ha : a ≈ a') (hb : b ≈ b') :
    rawMul a b ≈ rawMul a' b' := by
  show (a.num * b.num) * (a'.den * b'.den) = (a'.num * b'.num) * (a.den * b.den)
  have ha' : a.num * a'.den = a'.num * a.den := ha
  have hb' : b.num * b'.den = b'.num * b.den := hb
  calc (a.num * b.num) * (a'.den * b'.den)
      = (a.num * a'.den) * (b.num * b'.den) := by
        rw [Int.mul_assoc, ← Int.mul_assoc b.num a'.den, Int.mul_comm b.num a'.den,
            Int.mul_assoc a'.den b.num, ← Int.mul_assoc]
    _ = (a'.num * a.den) * (b'.num * b.den) := by rw [ha', hb']
    _ = (a'.num * b'.num) * (a.den * b.den) := by
        rw [Int.mul_assoc, ← Int.mul_assoc a.den b'.num, Int.mul_comm a.den b'.num,
            Int.mul_assoc b'.num a.den, ← Int.mul_assoc]

private theorem rawInv_wd {a a' : RawQ} (ha : a ≈ a') : rawInv a ≈ rawInv a' := by
  have ha' : a.num * a'.den = a'.num * a.den := ha
  have hda : 0 < a.den := a.den_pos
  have hda' : 0 < a'.den := a'.den_pos
  unfold rawInv
  split
  · rename_i hpos
    have hpos' : 0 < a'.num := by
      have h1 : 0 < a.num * a'.den := Int.mul_pos hpos hda'
      rw [ha'] at h1
      by_cases hle : a'.num ≤ 0
      · have h2 : a'.num * a.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega)
        omega
      · omega
    simp only [hpos', ↓reduceDIte]
    show a.den * a'.num = a'.den * a.num
    rw [Int.mul_comm a.den a'.num, Int.mul_comm a'.den a.num, ha']
  · rename_i hnpos
    split
    · rename_i hneg
      have hneg' : a'.num < 0 := by
        have h1 : a.num * a'.den < 0 := by
          have := Int.mul_pos (show 0 < -a.num by omega) hda'
          rw [Int.neg_mul] at this; omega
        rw [ha'] at h1
        by_cases hge : 0 ≤ a'.num
        · have h2 : 0 ≤ a'.num * a.den := Int.mul_nonneg hge (by omega)
          omega
        · omega
      have hnpos' : ¬(0 < a'.num) := by omega
      simp only [hnpos', hneg', ↓reduceDIte]
      show (-a.den) * (-a'.num) = (-a'.den) * (-a.num)
      rw [Int.neg_mul_neg, Int.neg_mul_neg, Int.mul_comm a.den a'.num, Int.mul_comm a'.den a.num, ha']
    · rename_i hnneg
      have hz : a.num = 0 := by omega
      have hz' : a'.num = 0 := by
        rw [hz, Int.zero_mul] at ha'
        have hda_ne : a.den ≠ 0 := by omega
        exact Int.eq_of_mul_eq_mul_right hda_ne (by rw [Int.zero_mul]; exact ha'.symm)
      have hnpos' : ¬(0 < a'.num) := by omega
      have hnneg' : ¬(a'.num < 0) := by omega
      simp only [hnpos', hnneg', ↓reduceDIte]
      rfl

private theorem rawLe_wd {a a' b b' : RawQ} (ha : a ≈ a') (hb : b ≈ b') :
    rawLe a b = rawLe a' b' := by
  have ha' : a.num * a'.den = a'.num * a.den := ha
  have hb' : b.num * b'.den = b'.num * b.den := hb
  have h1 : ∀ {x y : RawQ}, rawLe x y → x ≈ a' → y ≈ b' → rawLe a' b' := by
    intro x y hxy hx hy
    have hx' : x.num * a'.den = a'.num * x.den := hx
    have hy' : y.num * b'.den = b'.num * y.den := hy
    have hxy' : x.num * y.den ≤ y.num * x.den := hxy
    have hpos : 0 < x.den * y.den := Int.mul_pos x.den_pos y.den_pos
    have hpos' : 0 < a'.den * b'.den := Int.mul_pos a'.den_pos b'.den_pos
    have hmul : (x.num * y.den) * (a'.den * b'.den) ≤ (y.num * x.den) * (a'.den * b'.den) :=
      Int.mul_le_mul_of_nonneg_right hxy' (by omega)
    have hlhs : (x.num * y.den) * (a'.den * b'.den) = (a'.num * b'.den) * (x.den * y.den) := by
      calc (x.num * y.den) * (a'.den * b'.den)
          = (x.num * a'.den) * (y.den * b'.den) := by
            rw [Int.mul_assoc, ← Int.mul_assoc y.den a'.den, Int.mul_comm y.den a'.den,
                Int.mul_assoc a'.den y.den, ← Int.mul_assoc]
        _ = (a'.num * x.den) * (y.den * b'.den) := by rw [hx']
        _ = (a'.num * b'.den) * (x.den * y.den) := by
            rw [Int.mul_assoc, Int.mul_comm y.den b'.den, ← Int.mul_assoc x.den b'.den,
                Int.mul_comm x.den b'.den, Int.mul_assoc b'.den x.den, ← Int.mul_assoc]
    have hrhs : (y.num * x.den) * (a'.den * b'.den) = (b'.num * a'.den) * (x.den * y.den) := by
      calc (y.num * x.den) * (a'.den * b'.den)
          = (y.num * b'.den) * (x.den * a'.den) := by
            rw [Int.mul_assoc, Int.mul_comm a'.den b'.den, ← Int.mul_assoc x.den b'.den,
                Int.mul_comm x.den b'.den, Int.mul_assoc b'.den x.den, ← Int.mul_assoc]
        _ = (b'.num * y.den) * (x.den * a'.den) := by rw [hy']
        _ = (b'.num * a'.den) * (x.den * y.den) := by
            rw [Int.mul_assoc, Int.mul_comm x.den a'.den, ← Int.mul_assoc y.den a'.den,
                Int.mul_comm y.den a'.den, Int.mul_assoc a'.den y.den, ← Int.mul_assoc,
                Int.mul_comm y.den x.den]
    rw [hlhs, hrhs] at hmul
    by_cases hle : a'.num * b'.den ≤ b'.num * a'.den
    · exact hle
    · have hgt : b'.num * a'.den < a'.num * b'.den := by omega
      have hgt2 : (b'.num * a'.den) * (x.den * y.den) < (a'.num * b'.den) * (x.den * y.den) :=
        Int.mul_lt_mul_of_pos_right hgt hpos
      omega
  apply propext
  constructor
  · intro h; exact h1 h ha hb
  · intro h
    have h1' : ∀ {x y : RawQ}, rawLe x y → x ≈ a → y ≈ b → rawLe a b := by
      intro x y hxy hx hy
      have hx' : x.num * a.den = a.num * x.den := hx
      have hy' : y.num * b.den = b.num * y.den := hy
      have hxy' : x.num * y.den ≤ y.num * x.den := hxy
      have hpos : 0 < x.den * y.den := Int.mul_pos x.den_pos y.den_pos
      have hpos' : 0 < a.den * b.den := Int.mul_pos a.den_pos b.den_pos
      have hmul : (x.num * y.den) * (a.den * b.den) ≤ (y.num * x.den) * (a.den * b.den) :=
        Int.mul_le_mul_of_nonneg_right hxy' (by omega)
      have hlhs : (x.num * y.den) * (a.den * b.den) = (a.num * b.den) * (x.den * y.den) := by
        calc (x.num * y.den) * (a.den * b.den)
            = (x.num * a.den) * (y.den * b.den) := by
              rw [Int.mul_assoc, ← Int.mul_assoc y.den a.den, Int.mul_comm y.den a.den,
                  Int.mul_assoc a.den y.den, ← Int.mul_assoc]
          _ = (a.num * x.den) * (y.den * b.den) := by rw [hx']
          _ = (a.num * b.den) * (x.den * y.den) := by
              rw [Int.mul_assoc, Int.mul_comm y.den b.den, ← Int.mul_assoc x.den b.den,
                  Int.mul_comm x.den b.den, Int.mul_assoc b.den x.den, ← Int.mul_assoc]
      have hrhs : (y.num * x.den) * (a.den * b.den) = (b.num * a.den) * (x.den * y.den) := by
        calc (y.num * x.den) * (a.den * b.den)
            = (y.num * b.den) * (x.den * a.den) := by
              rw [Int.mul_assoc, Int.mul_comm a.den b.den, ← Int.mul_assoc x.den b.den,
                  Int.mul_comm x.den b.den, Int.mul_assoc b.den x.den, ← Int.mul_assoc]
          _ = (b.num * y.den) * (x.den * a.den) := by rw [hy']
          _ = (b.num * a.den) * (x.den * y.den) := by
              rw [Int.mul_assoc, Int.mul_comm x.den a.den, ← Int.mul_assoc y.den a.den,
                  Int.mul_comm y.den a.den, Int.mul_assoc a.den y.den, ← Int.mul_assoc,
                  Int.mul_comm y.den x.den]
      rw [hlhs, hrhs] at hmul
      by_cases hle : a.num * b.den ≤ b.num * a.den
      · exact hle
      · have hgt : b.num * a.den < a.num * b.den := by omega
        have hgt2 : (b.num * a.den) * (x.den * y.den) < (a.num * b.den) * (x.den * y.den) :=
          Int.mul_lt_mul_of_pos_right hgt hpos
        omega
    exact h1' h (RawQ.equiv_symm ha) (RawQ.equiv_symm hb)

def qAdd : ExactQ → ExactQ → ExactQ :=
  Quotient.lift₂ (fun a b => Quotient.mk rawQSetoid (rawAdd a b))
    (fun _ _ _ _ ha hb => Quotient.sound (rawAdd_wd ha hb))

def qNeg : ExactQ → ExactQ :=
  Quotient.lift (fun a => Quotient.mk rawQSetoid (rawNeg a))
    (fun _ _ ha => Quotient.sound (rawNeg_wd ha))

def qSub (a b : ExactQ) : ExactQ := qAdd a (qNeg b)

def qMul : ExactQ → ExactQ → ExactQ :=
  Quotient.lift₂ (fun a b => Quotient.mk rawQSetoid (rawMul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (rawMul_wd ha hb))

def qInv : ExactQ → ExactQ :=
  Quotient.lift (fun a => Quotient.mk rawQSetoid (rawInv a))
    (fun _ _ ha => Quotient.sound (rawInv_wd ha))

def qDiv (a b : ExactQ) : ExactQ := qMul a (qInv b)

def qLe : ExactQ → ExactQ → Prop :=
  Quotient.lift₂ rawLe (fun _ _ _ _ ha hb => rawLe_wd ha hb)

def qLt (a b : ExactQ) : Prop := qLe a b ∧ a ≠ b

/-- Theorem 22 (Constructive `LinOrdField` instance on exact rationals `ExactQ`, zero custom axioms). -/
instance exactQLinOrdField : LinOrdField ExactQ where
  add := qAdd
  sub := qSub
  mul := qMul
  div := qDiv
  neg := qNeg
  zero := mkQ 0 1 (by omega)
  one := mkQ 1 1 (by omega)
  le := qLe
  lt := qLt
  add_comm := fun a b => Quotient.inductionOn₂ a b fun x y => Quotient.sound <| by
    show (x.num * y.den + y.num * x.den) * (y.den * x.den) =
         (y.num * x.den + x.num * y.den) * (x.den * y.den)
    rw [Int.add_comm (x.num * y.den), Int.mul_comm y.den x.den]
  add_assoc := fun a b c => Quotient.inductionOn₃ a b c fun x y z => Quotient.sound <| by
    show ((x.num * y.den + y.num * x.den) * z.den + z.num * (x.den * y.den)) * (x.den * (y.den * z.den)) =
         (x.num * (y.den * z.den) + (y.num * z.den + z.num * y.den) * x.den) * ((x.den * y.den) * z.den)
    have hden : x.den * (y.den * z.den) = (x.den * y.den) * z.den := (Int.mul_assoc x.den y.den z.den).symm
    rw [hden]
    apply congrArg (· * ((x.den * y.den) * z.den))
    rw [Int.add_mul, Int.add_mul]
    have t1 : (x.num * y.den) * z.den = x.num * (y.den * z.den) := Int.mul_assoc _ _ _
    have t2 : (y.num * x.den) * z.den = (y.num * z.den) * x.den := by
      rw [Int.mul_assoc, Int.mul_comm x.den z.den, ← Int.mul_assoc]
    have t3 : z.num * (x.den * y.den) = (z.num * y.den) * x.den := by
      rw [Int.mul_comm x.den y.den, ← Int.mul_assoc]
    rw [t1, t2, t3, Int.add_assoc]
  zero_add := fun a => Quotient.inductionOn a fun x => Quotient.sound <| by
    show (0 * x.den + x.num * 1) * x.den = x.num * (1 * x.den)
    rw [Int.zero_mul, Int.zero_add, Int.mul_one, Int.one_mul]
  add_neg_cancel := fun a => Quotient.inductionOn a fun x => Quotient.sound <| by
    show (x.num * x.den + (-x.num) * x.den) * 1 = 0 * (x.den * x.den)
    rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]
  sub_eq_add_neg := fun _ _ => rfl
  mul_comm := fun a b => Quotient.inductionOn₂ a b fun x y => Quotient.sound <| by
    show (x.num * y.num) * (y.den * x.den) = (y.num * x.num) * (x.den * y.den)
    rw [Int.mul_comm x.num y.num, Int.mul_comm y.den x.den]
  mul_assoc := fun a b c => Quotient.inductionOn₃ a b c fun x y z => Quotient.sound <| by
    show ((x.num * y.num) * z.num) * (x.den * (y.den * z.den)) =
         (x.num * (y.num * z.num)) * ((x.den * y.den) * z.den)
    rw [Int.mul_assoc x.num y.num z.num, Int.mul_assoc x.den y.den z.den]
  one_mul := fun a => Quotient.inductionOn a fun x => Quotient.sound <| by
    show (1 * x.num) * x.den = x.num * (1 * x.den)
    rw [Int.one_mul, Int.one_mul]
  left_distrib := fun a b c => Quotient.inductionOn₃ a b c fun x y z => Quotient.sound <| by
    show (x.num * (y.num * z.den + z.num * y.den)) * ((x.den * y.den) * (x.den * z.den)) =
         ((x.num * y.num) * (x.den * z.den) + (x.num * z.num) * (x.den * y.den)) * (x.den * (y.den * z.den))
    rw [Int.mul_add, Int.add_mul, Int.add_mul]
    have t1 : (x.num * (y.num * z.den)) * ((x.den * y.den) * (x.den * z.den)) =
              ((x.num * y.num) * (x.den * z.den)) * (x.den * (y.den * z.den)) := by
      have e1 : (x.num * (y.num * z.den)) * ((x.den * y.den) * (x.den * z.den)) =
                ((x.num * y.num) * (x.den * z.den)) * (z.den * (x.den * y.den)) := by
        rw [← Int.mul_assoc x.num y.num z.den, Int.mul_assoc (x.num * y.num) z.den,
            Int.mul_comm (x.den * y.den) (x.den * z.den),
            ← Int.mul_assoc z.den (x.den * z.den), Int.mul_comm z.den (x.den * z.den),
            Int.mul_assoc (x.den * z.den) z.den, ← Int.mul_assoc]
      rw [e1, Int.mul_comm z.den (x.den * y.den), Int.mul_assoc x.den y.den z.den]
    have t2 : (x.num * (z.num * y.den)) * ((x.den * y.den) * (x.den * z.den)) =
              ((x.num * z.num) * (x.den * y.den)) * (x.den * (y.den * z.den)) := by
      have e2 : (x.num * (z.num * y.den)) * ((x.den * y.den) * (x.den * z.den)) =
                ((x.num * z.num) * (x.den * y.den)) * (y.den * (x.den * z.den)) := by
        rw [← Int.mul_assoc x.num z.num y.den, Int.mul_assoc (x.num * z.num) y.den,
            ← Int.mul_assoc y.den (x.den * y.den), Int.mul_comm y.den (x.den * y.den),
            Int.mul_assoc (x.den * y.den) y.den, ← Int.mul_assoc]
      rw [e2, Int.mul_comm y.den (x.den * z.den), Int.mul_assoc x.den z.den y.den,
          Int.mul_comm z.den y.den]
    rw [t1, t2]
  zero_ne_one := by
    intro h
    have heq : RawQ.equiv ⟨0, 1, by omega⟩ ⟨1, 1, by omega⟩ := Quotient.exact h
    simp [RawQ.equiv] at heq
  mul_inv_cancel := fun a ha => Quotient.inductionOn a (fun x hx => Quotient.sound <| by
    have hxne : x.num ≠ 0 := by
      intro h0
      apply hx
      apply Quotient.sound
      show x.num * 1 = 0 * x.den
      rw [h0]; simp
    show (x.num * (1 * (rawInv x).num)) * 1 = 1 * (x.den * (1 * (rawInv x).den))
    unfold rawInv
    by_cases hpos : 0 < x.num
    · simp only [hpos, ↓reduceDIte]
      rw [Int.one_mul, Int.one_mul, Int.mul_one, Int.one_mul, Int.mul_comm]
    · have hneg : x.num < 0 := by omega
      simp only [hpos, hneg, ↓reduceDIte]
      rw [Int.one_mul, Int.one_mul, Int.mul_one, Int.one_mul, Int.mul_neg, Int.mul_neg, Int.mul_comm]
  ) ha
  div_eq_mul_inv := fun a b => Quotient.inductionOn₂ a b fun x y => Quotient.sound <| by
    show (x.num * (rawInv y).num) * (x.den * (1 * (rawInv y).den)) =
         (x.num * (1 * (rawInv y).num)) * (x.den * (rawInv y).den)
    rw [Int.one_mul, Int.one_mul]
  le_refl := fun a => Quotient.inductionOn a fun x => Int.le_refl _
  le_trans := fun {a b c} => Quotient.inductionOn₃ a b c fun x y z h1 h2 => by
    show x.num * z.den ≤ z.num * x.den
    have h1' : x.num * y.den ≤ y.num * x.den := h1
    have h2' : y.num * z.den ≤ z.num * y.den := h2
    have h3 : (x.num * y.den) * z.den ≤ (y.num * x.den) * z.den :=
      Int.mul_le_mul_of_nonneg_right h1' (by have := z.den_pos; omega)
    have h4 : (y.num * z.den) * x.den ≤ (z.num * y.den) * x.den :=
      Int.mul_le_mul_of_nonneg_right h2' (by have := x.den_pos; omega)
    have heq1 : (y.num * x.den) * z.den = (y.num * z.den) * x.den := by
      rw [Int.mul_assoc, Int.mul_comm x.den z.den, ← Int.mul_assoc]
    have h5 : (x.num * z.den) * y.den ≤ (z.num * x.den) * y.den := by
      have hl : (x.num * y.den) * z.den = (x.num * z.den) * y.den := by
        rw [Int.mul_assoc, Int.mul_comm y.den z.den, ← Int.mul_assoc]
      have hr : (z.num * y.den) * x.den = (z.num * x.den) * y.den := by
        rw [Int.mul_assoc, Int.mul_comm y.den x.den, ← Int.mul_assoc]
      rw [← hl, ← hr]
      exact Int.le_trans h3 (heq1 ▸ h4)
    have hy : 0 < y.den := y.den_pos
    by_cases hle : x.num * z.den ≤ z.num * x.den
    · exact hle
    · have hgt := Int.mul_lt_mul_of_pos_right (show z.num * x.den < x.num * z.den by omega) hy
      omega
  le_antisymm := fun {a b} => Quotient.inductionOn₂ a b fun x y h1 h2 => Quotient.sound <| by
    have h1' : x.num * y.den ≤ y.num * x.den := h1
    have h2' : y.num * x.den ≤ x.num * y.den := h2
    exact Int.le_antisymm h1' h2'
  le_total := fun a b => Quotient.inductionOn₂ a b fun x y => by
    show x.num * y.den ≤ y.num * x.den ∨ y.num * x.den ≤ x.num * y.den
    omega
  lt_iff_le_ne := fun _ _ => Iff.rfl
  add_le_add_l := fun {a b} c => Quotient.inductionOn₃ a b c fun x y z h => by
    show (z.num * x.den + x.num * z.den) * (z.den * y.den) ≤
         (z.num * y.den + y.num * z.den) * (z.den * x.den)
    have h' : x.num * y.den ≤ y.num * x.den := h
    rw [Int.add_mul, Int.add_mul]
    have hsame : (z.num * x.den) * (z.den * y.den) = (z.num * y.den) * (z.den * x.den) := by
      rw [Int.mul_assoc, Int.mul_comm z.den y.den, ← Int.mul_assoc x.den y.den,
          Int.mul_comm x.den y.den, Int.mul_assoc y.den x.den, ← Int.mul_assoc,
          Int.mul_comm x.den z.den]
    have hdiff : (x.num * z.den) * (z.den * y.den) ≤ (y.num * z.den) * (z.den * x.den) := by
      have hz2 : 0 ≤ z.den * z.den := Int.mul_nonneg (by have := z.den_pos; omega) (by have := z.den_pos; omega)
      have hm := Int.mul_le_mul_of_nonneg_right h' hz2
      have hl : (x.num * y.den) * (z.den * z.den) = (x.num * z.den) * (z.den * y.den) := by
        rw [Int.mul_assoc, Int.mul_comm y.den (z.den * z.den), Int.mul_assoc z.den z.den y.den,
            ← Int.mul_assoc]
      have hr : (y.num * x.den) * (z.den * z.den) = (y.num * z.den) * (z.den * x.den) := by
        rw [Int.mul_assoc, Int.mul_comm x.den (z.den * z.den), Int.mul_assoc z.den z.den x.den,
            ← Int.mul_assoc]
      rw [← hl, ← hr]
      exact hm
    rw [hsame]
    exact Int.add_le_add_left hdiff _
  mul_nonneg := fun {a b} => Quotient.inductionOn₂ a b fun x y hx hy => by
    show 0 * (x.den * y.den) ≤ (x.num * y.num) * 1
    have hx' : 0 ≤ x.num := by
      have h : 0 * x.den ≤ x.num * 1 := hx
      simp at h; exact h
    have hy' : 0 ≤ y.num := by
      have h : 0 * y.den ≤ y.num * 1 := hy
      simp at h; exact h
    rw [Int.zero_mul, Int.mul_one]
    exact Int.mul_nonneg hx' hy'

/-! ### Exact 4D Benchmark Witness (Section 10) over `ExactQ` -/

/-- Exact 4D diagonal target `ρ = diag(3/5, 2/5, 0, 0)` factored as `R R^T` on `P = diag(1,1,0,0)`.
    We use rational factor `R = diag(3/5, 4/5, 0, 0)` giving `ρ = R R^T = diag(9/25, 16/25, 0, 0)`,
    so `Tr(ρ) = 1` with exact rational square root! -/
def benchR : Mat ExactQ 4 := fun i j =>
  if i = j then
    match i.val with
    | 0 => mkQ 3 5 (by omega)
    | 1 => mkQ 4 5 (by omega)
    | _ => 0
  else 0

def benchP : Mat ExactQ 4 := fun i j =>
  if i = j ∧ i.val < 2 then 1 else 0

def benchQ : Mat ExactQ 4 := fun i j =>
  if i = j ∧ 2 ≤ i.val then 1 else 0

/-- Support-crossing jump `L₁` mapping `|0⟩ → (1/2)|2⟩ + (1/5)|3⟩` and `|1⟩ → (1/2)|2⟩`,
    with `γ₁ = 1`. Its exact leakage rate is:
    `a = (9/25)*(1/4 + 1/25) + (16/25)*(1/4) = (9/25)*(29/100) + 4/25 = 261/2500 + 400/2500 = 661/2500 = 0.2644`. -/
def benchL1 : Mat ExactQ 4 := fun i j =>
  match i.val, j.val with
  | 2, 0 => mkQ 1 2 (by omega)
  | 3, 0 => mkQ 1 5 (by omega)
  | 2, 1 => mkQ 1 2 (by omega)
  | _, _ => 0

/-- Support-rotating Hamiltonian `K` coupling `|0⟩ ↔ |2⟩` and `|1⟩ ↔ |3⟩` (symmetric). -/
def benchK : Mat ExactQ 4 := fun i j =>
  match i.val, j.val with
  | 0, 2 => mkQ 3 10 (by omega)
  | 2, 0 => mkQ 3 10 (by omega)
  | 1, 3 => mkQ 1 5 (by omega)
  | 3, 1 => mkQ 1 5 (by omega)
  | _, _ => 0

private theorem fin4_forall (P : Fin 4 → Prop)
    (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩)
    (h2 : P ⟨2, by omega⟩) (h3 : P ⟨3, by omega⟩) : ∀ i : Fin 4, P i := by
  intro ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3

private theorem benchQ_idem : matMul benchQ benchQ = benchQ := by
  funext i j
  revert j
  refine fin4_forall (fun i => ∀ j, matMul benchQ benchQ i j = benchQ i j) ?_ ?_ ?_ ?_ i
  all_goals intro j; refine fin4_forall (fun j => matMul benchQ benchQ _ j = benchQ _ j) ?_ ?_ ?_ ?_ j
  all_goals apply Quotient.sound; show _ * _ = _ * _; decide

private theorem benchQ_sym : matTrans benchQ = benchQ := by
  funext i j
  revert j
  refine fin4_forall (fun i => ∀ j, matTrans benchQ i j = benchQ i j) ?_ ?_ ?_ ?_ i
  all_goals intro j; refine fin4_forall (fun j => matTrans benchQ _ j = benchQ _ j) ?_ ?_ ?_ ?_ j
  all_goals rfl

private theorem benchQ_rho_l : matMul benchQ (matMul benchR (matTrans benchR)) = matZero := by
  funext i j
  revert j
  refine fin4_forall (fun i => ∀ j, matMul benchQ (matMul benchR (matTrans benchR)) i j = matZero i j) ?_ ?_ ?_ ?_ i
  all_goals intro j; refine fin4_forall (fun j => matMul benchQ (matMul benchR (matTrans benchR)) _ j = matZero _ j) ?_ ?_ ?_ ?_ j
  all_goals apply Quotient.sound; show _ * _ = _ * _; decide

private theorem benchQ_rho_r : matMul (matMul benchR (matTrans benchR)) benchQ = matZero := by
  funext i j
  revert j
  refine fin4_forall (fun i => ∀ j, matMul (matMul benchR (matTrans benchR)) benchQ i j = matZero i j) ?_ ?_ ?_ ?_ i
  all_goals intro j; refine fin4_forall (fun j => matMul (matMul benchR (matTrans benchR)) benchQ _ j = matZero _ j) ?_ ?_ ?_ ?_ j
  all_goals apply Quotient.sound; show _ * _ = _ * _; decide

/-- Theorem 23 (Exact 4D leaking GKLS benchmark witness: `a_L(ρ) = 661 / 2500 > 0`). -/
theorem bench_4d_leaking_exact :
    matTr (matMul benchQ (gklsGen benchK [(1, benchL1)] (matMul benchR (matTrans benchR)))) =
      mkQ 661 2500 (by omega) := by
  rw [gkls_leakage_sum_rule benchQ benchK benchR [(1, benchL1)]
      benchQ_idem benchQ_sym benchQ_rho_l benchQ_rho_r]
  apply Quotient.sound
  show _ * _ = _ * _
  decide

/-- Theorem 24 (Exact 4D Hamiltonian-rotation non-leaking witness: `a_L(ρ) = 0`). -/
theorem bench_4d_hamiltonian_zero_leakage :
    matTr (matMul benchQ (gklsGen benchK [] (matMul benchR (matTrans benchR)))) = 0 := by
  rw [gkls_leakage_sum_rule benchQ benchK benchR []
      benchQ_idem benchQ_sym benchQ_rho_l benchQ_rho_r]
  rfl

/-- Theorem 25 (Exact SSH benchmark parameter certification):
    For both Section 10 parameter sets (`t₁ = 37/100, t₂ = 1, δ = 3` and `t₁ = 72/100, t₂ = 1, δ = 4`),
    the strict non-resonance condition `δ > 2(t₁ + t₂)` holds. -/
theorem bench_ssh_params_nonresonant :
    let t1A := mkQ 37 100 (by omega)
    let t2  := mkQ 1 1 (by omega)
    let dA  := mkQ 3 1 (by omega)
    let t1B := mkQ 72 100 (by omega)
    let dB  := mkQ 4 1 (by omega)
    ((t1A + t2) + (t1A + t2) < dA) ∧ ((t1B + t2) + (t1B + t2) < dB) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · show (rawAdd (rawAdd ⟨37, 100, by omega⟩ ⟨1, 1, by omega⟩)
                 (rawAdd ⟨37, 100, by omega⟩ ⟨1, 1, by omega⟩)).num * 1 ≤
         3 * (rawAdd (rawAdd ⟨37, 100, by omega⟩ ⟨1, 1, by omega⟩)
                     (rawAdd ⟨37, 100, by omega⟩ ⟨1, 1, by omega⟩)).den
    decide
  · intro h
    have heq : (rawAdd (rawAdd ⟨37, 100, by omega⟩ ⟨1, 1, by omega⟩)
                       (rawAdd ⟨37, 100, by omega⟩ ⟨1, 1, by omega⟩)).num * 1 =
               3 * (rawAdd (rawAdd ⟨37, 100, by omega⟩ ⟨1, 1, by omega⟩)
                           (rawAdd ⟨37, 100, by omega⟩ ⟨1, 1, by omega⟩)).den := Quotient.exact h
    exact absurd heq (by decide)
  · show (rawAdd (rawAdd ⟨72, 100, by omega⟩ ⟨1, 1, by omega⟩)
                 (rawAdd ⟨72, 100, by omega⟩ ⟨1, 1, by omega⟩)).num * 1 ≤
         4 * (rawAdd (rawAdd ⟨72, 100, by omega⟩ ⟨1, 1, by omega⟩)
                     (rawAdd ⟨72, 100, by omega⟩ ⟨1, 1, by omega⟩)).den
    decide
  · intro h
    have heq : (rawAdd (rawAdd ⟨72, 100, by omega⟩ ⟨1, 1, by omega⟩)
                       (rawAdd ⟨72, 100, by omega⟩ ⟨1, 1, by omega⟩)).num * 1 =
               4 * (rawAdd (rawAdd ⟨72, 100, by omega⟩ ⟨1, 1, by omega⟩)
                           (rawAdd ⟨72, 100, by omega⟩ ⟨1, 1, by omega⟩)).den := Quotient.exact h
    exact absurd heq (by decide)

end SupportLeakageSSH
