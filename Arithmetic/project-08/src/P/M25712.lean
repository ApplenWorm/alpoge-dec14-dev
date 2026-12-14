module
public import P.M99718

@[expose] public section

noncomputable section
namespace w387988.Integral
open NumberField Height Module Polynomial w439130.V w351061 w387988.w897473

private lemma w190930 {F : Type} [Field F] [NumberField F] (t : F) :
    w557612 1 (t ^ 2) 0 = ht t / 3 := by
  have w573381 : ![(0 : F) ^ 6, 1 ^ 3, (t ^ 2) ^ 2] = ![0, 1, t ^ 4] := by
    ext i; fin_cases i <;> simp; ring
  unfold w557612 ht
  rw [w573381, logHeight_cons_zero, logHeight_swap, ← logHeight₁_eq_logHeight, logHeight₁_pow]
  push_cast
  field_simp
  ring

private lemma w787537 (w580392 : w127424) {F E : Type} [Field F] [NumberField F] [Field E]
    [NumberField E] (f : F →+* E) (t : F) (w846707 : 4 + 27 * t ^ 4 ≠ 0) : ht (f t) = ht t := by
  obtain ⟨C, -, h⟩ := w580392
  have hd : 4 * (1 : F) ^ 3 + 27 * (t ^ 2) ^ 2 ≠ 0 := by
    convert w846707 using 1; ring
  have h1 := (h F 1 (t ^ 2) 0 t (by ring) hd).2.2.2.2 E f
  rw [map_one, map_pow, map_zero, w190930, w190930] at h1
  linarith

theorem w645699 (w580392 : w127424) {F E : Type} [Field F] [NumberField F] [Field E]
    [NumberField E] (f : F →+* E) (z : F) : ht (f z) = ht z := by
  by_cases h0 : 4 + 27 * z ^ 4 = 0
  · have hz : z ≠ 0 := by
      rintro rfl; norm_num at h0
    have hi : 4 + 27 * z⁻¹ ^ 4 ≠ 0 := by
      intro h'
      have h'' : 4 * z ^ 4 + 27 = 0 := by
        have w188328 : z ^ 4 ≠ 0 := pow_ne_zero 4 hz
        field_simp at h'
        linear_combination h'
      have w060022 : (713 : F) = 0 := by linear_combination 27 * h'' - 4 * h0
      norm_num at w060022
    have key := w787537 w580392 f z⁻¹ hi
    rw [map_inv₀] at key
    unfold ht at key ⊢
    rwa [logHeight₁_inv, logHeight₁_inv] at key
  · exact w787537 w580392 f z h0

end w387988.Integral
