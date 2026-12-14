module
public import P.M76072

@[expose] public section

noncomputable section

namespace w387988.w623502

open Polynomial Module w387988.w897473

private theorem w012753 {f g : ℚ[X]} (hf : Squarefree f) (hd : 0 < f.natDegree) :
    g ^ 2 ≠ f := by
  rintro rfl
  rw [natDegree_pow, natDegree_eq_zero_of_isUnit (hf g (sq g).symm.dvd)] at hd
  exact hd.false

private theorem w019423 {f : ℚ[X]} (hf : Squarefree f) (hd : 0 < f.natDegree) :
    Irreducible (X ^ 2 - C f : ℚ[X][X]) := by
  have hm : (X ^ 2 - C f : ℚ[X][X]).Monic := monic_X_pow_sub_C f two_ne_zero
  have h2 : (X ^ 2 - C f : ℚ[X][X]).natDegree = 2 := natDegree_X_pow_sub_C
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three h2.ge (by rw [h2]; norm_num)]
  refine Multiset.eq_zero_of_forall_notMem fun g hg => ?_
  rw [mem_roots hm.ne_zero, IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hg
  exact w012753 hf hd hg

private theorem w734648 {f : ℚ[X]} (hf : f.natDegree = 6) :
    w027929 (X ^ 2 - C f : ℚ[X][X]) 6 := by
  refine ⟨by rw [natDegree_X_pow_sub_C]; norm_num, fun i => ?_⟩
  rw [coeff_sub, coeff_X_pow, coeff_C]
  split_ifs <;> simp_all

private theorem w296859 (f : ℚ[X]) :
    {p : ℚ × ℚ | (X ^ 2 - C f : ℚ[X][X]).evalEval p.1 p.2 = 0} = w622199 2 f := by
  ext p
  simp [w622199, sub_eq_zero, evalEval_C]

theorem w166619 : w745541 := by
  intro w849866 w068489 G w810774 f hf hsq
  have hd : 0 < f.natDegree := by omega
  obtain ⟨K, _, _, t, y, hm⟩ := w849866 ℚ (X ^ 2 - C f) (w019423 hsq hd)
    (by rw [natDegree_X_pow_sub_C]; norm_num)
  obtain ⟨hc, hg⟩ := w068489 ℚ K f t y hsq hf hm
  have h := w810774 6 ℚ K (X ^ 2 - C f) t y hc hg hm (w734648 hf)
    (monic_X_pow_sub_C f two_ne_zero).isPrimitive
  rwa [w296859, finrank_self] at h

end w387988.w623502
