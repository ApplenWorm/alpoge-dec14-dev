module
public import P.M62182

@[expose] public section

namespace w387988

open w351061 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

noncomputable def w598550 (h i : ℕ) (τ : ℍ) : ℍ := ofComplex (((τ : ℂ) + i) / h)

theorem w679680 {h : ℕ} (hh : 0 < h) (i : ℕ) (τ : ℍ) :
    (w598550 h i τ : ℂ) = ((τ : ℂ) + i) / h := by
  have w588651 : 0 < (((τ : ℂ) + i) / h).im := by
    have hh' : (0 : ℝ) < h := by exact_mod_cast hh
    simp only [Complex.div_natCast_im, Complex.add_im, Complex.natCast_im, add_zero, coe_im]
    exact div_pos τ.im_pos hh'
  simp [w598550, ofComplex_apply_of_im_pos w588651]

theorem w639298 {h i j : ℕ} (hh : 0 < h) {γ δ : SL(2, ℤ)}
    (hm : !![1, (i : ℤ); 0, (h : ℤ)] * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
      (δ : Matrix (Fin 2) (Fin 2) ℤ) * !![1, (j : ℤ); 0, (h : ℤ)]) (τ : ℍ) :
    w598550 h i (γ • τ) = δ • w598550 h j τ := by
  have w614099 := congrFun (congrFun hm 0) 0
  have w704676 := congrFun (congrFun hm 0) 1
  have w931234 := congrFun (congrFun hm 1) 0
  have w341140 := congrFun (congrFun hm 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at w614099 w704676 w931234 w341140
  have hD : ((γ 1 0 : ℂ) * τ + γ 1 1) ≠ 0 := by
    have := UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ
    simpa [UpperHalfPlane.denom] using this
  apply UpperHalfPlane.ext
  rw [w679680 hh, coe_specialLinearGroup_apply, coe_specialLinearGroup_apply, w679680 hh]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  have w827268 : (h : ℤ) ≠ 0 := by exact_mod_cast hh.ne'
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have w960997 : δ 1 1 = γ 1 1 - j * γ 1 0 := by
    apply mul_left_cancel₀ w827268
    linear_combination -w341140 + (j : ℤ) * w931234
  have w196225 : ((δ 0 0 : ℤ) : ℂ) = γ 0 0 + i * γ 1 0 := by exact_mod_cast w614099.symm
  have w564439 : ((δ 1 0 : ℤ) : ℂ) = h * γ 1 0 := by exact_mod_cast w931234.symm
  have w670335 : ((δ 1 1 : ℤ) : ℂ) = γ 1 1 - j * γ 1 0 := by exact_mod_cast w960997
  have w986290 : (h : ℂ) * (δ 0 1 : ℤ) = γ 0 1 + i * γ 1 1 - (γ 0 0 + i * γ 1 0) * j := by
    rw [← w614099] at w704676
    exact_mod_cast (by linear_combination -w704676 : (h : ℤ) * δ 0 1 = γ 0 1 + i * γ 1 1 - (γ 0 0 + i * γ 1 0) * j)
  have hE : ((δ 1 0 : ℤ) : ℂ) * (((τ : ℂ) + j) / h) + (δ 1 1 : ℤ) = (γ 1 0 : ℂ) * τ + γ 1 1 := by
    rw [w564439, w670335]
    field_simp
    ring
  rw [hE, w196225]
  have hD' : (τ : ℂ) * γ 1 0 + γ 1 1 ≠ 0 := by rwa [mul_comm]
  field_simp
  rw [w986290]
  field_simp
  ring

end w387988
