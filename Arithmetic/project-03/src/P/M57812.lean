module
public import P.M64776

@[expose] public section

noncomputable section

namespace w439130.w250134

open w563048.V w655421 IntermediateField Module Polynomial

variable {k L : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed k] [w523590 k L]

theorem w443745 {z : L} (hz : w903725 k z) (P : v921748 k L) :
    w093574 k z P.u * w093574 k P.u z = 1 := by
  have h := w534764 hz (w847504 P) z
  rwa [w853243 hz, eq_comm] at h

theorem w191180 {z : L} (hz : w903725 k z) (P : v921748 k L) :
    P.1 (w093574 k z P.u) = WithZero.exp (w963748 k z P) := by
  have h := w443745 hz P
  have h2 : w093574 k P.u z ≠ 0 := right_ne_zero_of_mul_eq_one h
  rw [eq_inv_of_mul_eq_one_left h, map_inv₀, P.w719894 h2, w038727 hz, w084503, WithZero.exp_neg,
    inv_inv]

theorem w382563 {z : L} (hz : w903725 k z) {E : w385141 k L} (hE : 0 ≤ E) {f : L} (hf : f ∈ w169090 E) :
    w093574 k z f ∈ w169090 (w963748 k z + 2 • E) := by
  rw [w459524]
  intro P
  rw [w534764 hz (w847504 P) f, map_mul, w191180 hz P, Finsupp.add_apply,
    WithZero.exp_add]
  gcongr
  rw [Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
  have w076856 : 0 ≤ E P := hE P
  by_cases h1 : P.1 f ≤ 1
  · refine (w182509 P h1).trans ?_
    rw [← WithZero.exp_zero, WithZero.exp_le_exp]
    omega
  · have w029106 : f ≠ 0 := by
      rintro rfl
      simp at h1
    refine (w852390 P w029106).trans (WithZero.exp_le_exp.2 ?_)
    have h2 := (w904456 w029106).1 hf P
    have h3 : P.v121985 f < 0 := by
      rw [← not_le, v921748.w866371]
      exact h1
    omega

theorem w559259 {z : L} (hz : w903725 k z) {P : v921748 k L} {f : L} (hf : P.v121985 f = 1) :
    w093574 k z f ≠ 0 ∧ P.v121985 (w093574 k z f) = -w963748 k z P := by
  have w029106 : f ≠ 0 := by
    rintro rfl
    simp [v921748.v121985] at hf
  obtain ⟨w713276, w472461⟩ := w603569 P w029106 (by rw [hf]; simp)
  have hu0 : w093574 k z P.u ≠ 0 := left_ne_zero_of_mul_eq_one (w443745 hz P)
  rw [w534764 hz (w847504 P) f]
  refine ⟨mul_ne_zero hu0 w713276, ?_⟩
  rw [P.v232594 hu0 w713276, w472461, hf, sub_self, add_zero, v921748.v121985, w191180 hz P,
    WithZero.log_exp]

theorem w616412 {x z : L} (hx : w903725 k x) (hz : w903725 k z) (n : ℕ) (h : L) :
    h ∈ w943667 k x n ↔ h / w093574 k x z ^ n ∈ w943667 k z n := by
  have hw : w093574 k x z ≠ 0 := (w646193 hx).1 hz
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  have hn : (w093574 k x z ^ n)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hw)
  have hq : h / w093574 k x z ^ n ≠ 0 := div_ne_zero hh (pow_ne_zero _ hw)
  have w672845 : w269440 k (h / w093574 k x z ^ n) = w269440 k h - (n : ℤ) • w269440 k (w093574 k x z) := by
    rw [div_eq_mul_inv, w837436 hh hn, ← zpow_natCast, ← zpow_neg, w282975, neg_smul,
      ← sub_eq_add_neg]
  rw [w943667, w943667, w756711 hh, w756711 hq, w101210 hx hz, w672845, smul_add]
  have e : w269440 k h - (n : ℤ) • w269440 k (w093574 k x z) + ((n : ℤ) • w963748 k x + (n : ℤ) • w269440 k (w093574 k x z)) =
      w269440 k h + (n : ℤ) • w963748 k x := by abel
  rw [e]

end w439130.w250134
