module
public import P.M40232

namespace w439130.w611278.w960669.w607030
open MvPolynomial

public theorem w051858 : w322250 := by
  intro k _ n Δ f g hΔ h₀ hg hf hd hr
  have h₁ := map_dvd (finSuccEquiv k n) hr
  have e : finSuccEquiv k n (rename Fin.succ g) = Polynomial.C g := by
    clear hr hg h₁
    induction g using MvPolynomial.induction_on with
    | C a => simp [finSuccEquiv_apply]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, rename_X, finSuccEquiv_X_succ]
  rw [e] at h₁
  have h₂ := Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.1
    ((Polynomial.natDegree_le_of_dvd h₁ (Polynomial.C_ne_zero.2 hg)).trans_eq (Polynomial.natDegree_C g)))
  have h₃ := map_dvd (finSuccEquiv k n) hd
  rw [h₂, Polynomial.C_dvd_iff_dvd_coeff] at h₃
  have h₄ := h₃ Δ.totalDegree
  rw [totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2
    (hΔ.finSuccEquiv_coeff_isHomogeneous Δ.totalDegree 0 rfl)), finSuccEquiv_coeff_coeff, Finsupp.cons_zero_eq_single_zero]
    at h₄
  refine hf.not_unit ((MulEquiv.isUnit_map (finSuccEquiv k n)).1 (h₂ ▸ ?_))
  exact (isUnit_of_dvd_unit h₄ (h₀.isUnit.map C)).map Polynomial.C

end w439130.w611278.w960669.w607030
