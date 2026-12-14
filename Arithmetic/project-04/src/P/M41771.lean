module
public import P.M39924

@[expose] public section

namespace w387988.v622112

open w387988 w351061 NumberField Module Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [CharZero F]

abbrev w811353 (W : WeierstrassCurve F) : IntermediateField ℚ F :=
  IntermediateField.adjoin ℚ {w420111 W}

noncomputable def w179990 (W : WeierstrassCurve F) : WeierstrassCurve (w811353 W) :=
  WeierstrassCurve.ofJNe0Or1728 ⟨w420111 W, IntermediateField.mem_adjoin_simple_self ℚ (w420111 W)⟩

private noncomputable abbrev w515868 (W : WeierstrassCurve F) : w811353 W :=
  ⟨w420111 W, IntermediateField.mem_adjoin_simple_self ℚ (w420111 W)⟩

private lemma w427350 {W : WeierstrassCurve F} (w095346 : w420111 W ≠ 0) : w515868 W ≠ 0 := by
  intro h
  exact w095346 (congrArg Subtype.val h)

private lemma w449201 {W : WeierstrassCurve F} (hj₁ : w420111 W ≠ 1728) :
    w515868 W - 1728 ≠ 0 := by
  intro h
  apply hj₁
  have h' := congrArg (algebraMap (w811353 W) F) h
  rwa [map_sub, map_ofNat, map_zero, sub_eq_zero] at h'

private lemma w830567 {W : WeierstrassCurve F} (w095346 : w420111 W ≠ 0) (hj₁ : w420111 W ≠ 1728) :
    w420111 (w179990 W) = w515868 W := by
  have h₀ := w427350 w095346
  have h₁ := w449201 hj₁
  rw [w420111, w179990, WeierstrassCurve.ofJNe0Or1728_c₄, WeierstrassCurve.ofJNe0Or1728_Δ]
  field_simp

theorem w288668 {W : WeierstrassCurve F} (w095346 : w420111 W ≠ 0) (hj₁ : w420111 W ≠ 1728) :
    (w179990 W).Δ ≠ 0 := by
  rw [w179990, WeierstrassCurve.ofJNe0Or1728_Δ]
  exact mul_ne_zero (pow_ne_zero _ (w427350 w095346)) (pow_ne_zero _ (w449201 hj₁))

theorem w026929 {W : WeierstrassCurve F} (w095346 : w420111 W ≠ 0) (hj₁ : w420111 W ≠ 1728) :
    algebraMap (w811353 W) F (w420111 (w179990 W)) = w420111 W := by
  rw [w830567 w095346 hj₁]
  rfl

theorem w977561 {W : WeierstrassCurve F} (w095346 : w420111 W ≠ 0) (hj₁ : w420111 W ≠ 1728) :
    IntermediateField.adjoin ℚ {w420111 (w179990 W)} = (⊤ : IntermediateField ℚ (w811353 W)) := by
  apply IntermediateField.map_injective (w811353 W).val
  rw [IntermediateField.adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map,
    IntermediateField.fieldRange_val]
  have h : (w811353 W).val (w420111 (w179990 W)) = w420111 W := w026929 w095346 hj₁
  rw [h]

theorem w263519 [NumberField F] (W : WeierstrassCurve F) :
    finrank ℚ (w811353 W) ≤ finrank ℚ F :=
  Submodule.finrank_le (w811353 W).toSubalgebra.toSubmodule

end w387988.v622112
