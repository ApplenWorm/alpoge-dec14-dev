import Mathlib
import P.M61624

set_option autoImplicit false

namespace w581521.w608183

section w565336
variable {Z : Type} [Group Z]

noncomputable def w932604 (A B : Subgroup Z) : ℚ := (B.relIndex A : ℚ) / (A.relIndex B : ℚ)

def w227735 (A B : Subgroup Z) : Prop := B.relIndex A ≠ 0 ∧ A.relIndex B ≠ 0

theorem w440440 {A B : Subgroup Z} (h : w227735 A B) : w227735 B A := ⟨h.2, h.1⟩

theorem w050504 {A B C : Subgroup Z} (h : w227735 A B) (h' : w227735 B C) : w227735 A C :=
  ⟨Subgroup.relIndex_ne_zero_trans h'.1 h.1, Subgroup.relIndex_ne_zero_trans h.2 h'.2⟩

theorem w255851 (D A B : Subgroup Z) (hA : D ≤ A) (hB : D ≤ B) (hDA : D.relIndex A ≠ 0) :
    w932604 A B = (D.relIndex A : ℚ) / (D.relIndex B : ℚ) := by
  have e1 := Subgroup.relIndex_mul_relIndex D (A ⊓ B) A (le_inf hA hB) inf_le_left
  have e2 := Subgroup.relIndex_mul_relIndex D (A ⊓ B) B (le_inf hA hB) inf_le_right
  rw [Subgroup.inf_relIndex_left] at e1
  rw [Subgroup.inf_relIndex_right] at e2
  have hx : (D.relIndex (A ⊓ B) : ℚ) ≠ 0 := by
    intro h0
    apply hDA
    rw [← e1]
    simp only [Nat.cast_eq_zero] at h0
    simp [h0]
  unfold w932604
  rw [← e1, ← e2, Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hx]

theorem w380147 {A B C : Subgroup Z} (h : w227735 A B) (h' : w227735 B C) :
    w932604 A B * w932604 B C = w932604 A C := by
  have hAC := w050504 h h'
  set D := A ⊓ B ⊓ C with hD
  have dA : D.relIndex A ≠ 0 :=
    Subgroup.relIndex_inf_ne_zero (Subgroup.relIndex_inf_ne_zero (by simp [Subgroup.relIndex_self]) h.1) hAC.1
  have w187344 : D.relIndex B ≠ 0 :=
    Subgroup.relIndex_inf_ne_zero (Subgroup.relIndex_inf_ne_zero h.2 (by simp [Subgroup.relIndex_self])) h'.1
  have w849597 : D.relIndex C ≠ 0 :=
    Subgroup.relIndex_inf_ne_zero (Subgroup.relIndex_inf_ne_zero hAC.2 h'.2) (by simp [Subgroup.relIndex_self])
  have w053395 : D ≤ A := inf_le_left.trans inf_le_left
  have w635617 : D ≤ B := inf_le_left.trans inf_le_right
  have w013515 : D ≤ C := inf_le_right
  rw [ w255851 D A B w053395 w635617 dA, w255851 D B C w635617 w013515 w187344, w255851 D A C w053395 w013515 dA]
  have : (D.relIndex B : ℚ) ≠ 0 := by exact_mod_cast w187344
  field_simp

theorem w293501 {A B : Subgroup Z} (h : w227735 A B) : w932604 A B * w932604 B A = 1 := by
  unfold w932604
  have a : (B.relIndex A : ℚ) ≠ 0 := by exact_mod_cast h.1
  have b : (A.relIndex B : ℚ) ≠ 0 := by exact_mod_cast h.2
  field_simp

theorem w729417 {A B : Subgroup Z} (h : w227735 A B) : 0 < w932604 A B := by
  unfold w932604
  have a : (0 : ℚ) < B.relIndex A := by exact_mod_cast Nat.pos_of_ne_zero h.1
  have b : (0 : ℚ) < A.relIndex B := by exact_mod_cast Nat.pos_of_ne_zero h.2
  positivity

theorem w996577 (f : Z →* Z) (hf : Function.Injective f) (A B : Subgroup Z) :
    w932604 (A.map f) (B.map f) = w932604 A B := by
  unfold w932604
  rw [Subgroup.relIndex_map_map_of_injective _ _ hf, Subgroup.relIndex_map_map_of_injective _ _ hf]

theorem w360304 (f : Z →* Z) (hf : Function.Injective f) {A B : Subgroup Z} (h : w227735 A B) :
    w227735 (A.map f) (B.map f) := by
  unfold w227735
  rw [Subgroup.relIndex_map_map_of_injective _ _ hf, Subgroup.relIndex_map_map_of_injective _ _ hf]
  exact h

abbrev w110281 (z : Z) : Z →* Z := (MulAut.conj z).toMonoidHom

theorem w734097 (z : Z) : Function.Injective (w110281 z) := (MulAut.conj z).injective

theorem w394914 (a b : Z) : (w110281 b).comp (w110281 a) = w110281 (b * a) := by
  ext x
  simp [MulAut.conj_apply, mul_assoc]

theorem w456131 (K : Subgroup Z) (a b : Z) : (K.map (w110281 a)).map (w110281 b) = K.map (w110281 (b * a)) := by
  rw [Subgroup.map_map, w394914]

theorem w848594 (K : Subgroup Z) : K.map (w110281 1) = K := by
  have : w110281 (1 : Z) = MonoidHom.id Z := by
    ext x
    simp [MulAut.conj_apply]
  rw [this, Subgroup.map_id]

end w565336

theorem w776085 : w330313 := by
  intro Z _ K S t w hw hK w825365 hSK
  intro K₂
  have w917371 : ∀ z : Z, w227735 K (K.map (w110281 z)) := by
    intro z
    refine ⟨?_, hK z⟩
    have h := Subgroup.relIndex_map_map_of_injective K (K.map (w110281 z⁻¹)) (w734097 z)
    rw [ w456131, mul_inv_cancel, w848594] at h
    rw [h]
    exact hK z⁻¹
  have cm2 : ∀ a b : Z, w227735 (K.map (w110281 a)) (K.map (w110281 b)) := fun a b =>
    w050504 (w440440 (w917371 a)) (w917371 b)
  have w244176 : w227735 K S := ⟨hSK, w825365⟩
  set δ := w932604 (K.map (w110281 t)) K with hδ
  have s1 : w932604 (K.map (w110281 t⁻¹)) K = w932604 K (K.map (w110281 t)) := by
    rw [← w996577 (w110281 t) (w734097 t), w456131, mul_inv_cancel, w848594]
  have s1' : δ * w932604 (K.map (w110281 t⁻¹)) K = 1 := by
    rw [s1]; exact w293501 (w440440 (w917371 t))
  have s2 : w932604 (K.map (w110281 (w * t * w⁻¹))) K = δ := by
    rw [← w996577 (w110281 w⁻¹) (w734097 w⁻¹), w456131,
      show w⁻¹ * (w * t * w⁻¹) = t * w⁻¹ by group]
    have m1 := w380147 (cm2 (t * w⁻¹) t) (w440440 (w917371 t))
    have w066881 := w380147 (w440440 (w917371 (t * w⁻¹))) (w917371 w⁻¹)
    rw [← w066881, ← m1]
    have e : w932604 (K.map (w110281 (t * w⁻¹))) (K.map (w110281 t)) = w932604 (K.map (w110281 w⁻¹)) K := by
      rw [← w996577 (w110281 t) (w734097 t) (K.map (w110281 w⁻¹)) K, w456131]
    rw [e, mul_comm (w932604 _ K) δ, mul_assoc, w293501 (w440440 (w917371 w⁻¹)), mul_one]
  rw [hw] at s2
  rw [s2] at s1'
  have w383873 : 0 < δ := w729417 (w440440 (w917371 t))
  have d1 : δ = 1 := by nlinarith
  have w359483 : w227735 K₂ S := w050504 (w440440 (w917371 t)) w244176
  refine ⟨w359483.1, ?_⟩
  have key : w932604 K₂ S = w932604 K S := by
    rw [← w380147 (w440440 (w917371 t)) w244176]
    show δ * _ = _
    rw [d1, one_mul]
  unfold w932604 at key
  have a : (K₂.relIndex S : ℚ) ≠ 0 := by exact_mod_cast w359483.2
  have b : (K.relIndex S : ℚ) ≠ 0 := by exact_mod_cast w825365
  rw [div_eq_div_iff a b] at key
  exact_mod_cast key

end w581521.w608183
