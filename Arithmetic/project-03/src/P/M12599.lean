import P.M98976
import P.M89297
import P.M66894
import P.M77424
import P.M82723

namespace w242173.K

open MvPolynomial w217432
variable {J : Type} [Fintype J] {ι : J → Type} [∀ j, Fintype (ι j)]

theorem w779016 {σ : Type} (k : w870640) (f : MvPolynomial σ w340002) :
    ∃ T : Finset (MvPolynomial σ w340002), (∀ m ∈ T, ∀ d, m.coeff d ∈ k) ∧
      f ∈ Ideal.span (T : Set (MvPolynomial σ w340002)) ∧
      ∀ x : σ → w340002, (∀ g : v419327 k, eval (fun i => g.1 (x i)) f = 0) → ∀ m ∈ T, eval x m = 0 := by
  classical
  obtain ⟨b, h1, -, h2, h3⟩ := exists_linearIndepOn_id_extension
    (linearIndepOn_empty (FixedPoints.subfield (v419327 k) w340002) id) (Set.empty_subset (f.coeffs : Set w340002))
  lift b to Finset w340002 using f.coeffs.finite_toSet.subset h1
  have h4 : ∀ d, ∃ c : w340002 → FixedPoints.subfield (v419327 k) w340002, ∑ a ∈ b, c a • a = f.coeff d :=
    fun d => by
      by_cases h : f.coeff d = 0
      · exact ⟨0, by simp [h]⟩
      · obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 (h2 (coeff_mem_coeffs d h))
        exact ⟨c, hc⟩
  choose c hc using h4
  let F : w340002 → MvPolynomial σ w340002 := fun a => ∑ d ∈ f.support, monomial d (c d a : w340002)
  have h5 : f = ∑ a ∈ b, C a * F a := by
    simp only [F, Finset.mul_sum, C_mul_monomial]
    rw [Finset.sum_comm]
    refine f.as_sum.trans (Finset.sum_congr rfl fun d _ => ?_)
    rw [← map_sum, ← hc]
    exact congrArg _ (Finset.sum_congr rfl fun a _ => mul_comm _ _)
  refine ⟨b.image F, ?_, h5 ▸ Ideal.sum_mem _ fun a ha => Ideal.mul_mem_left _ _
    (Ideal.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem F ha))), fun x hx => ?_⟩
  · simp only [Finset.forall_mem_image, F, coeff_sum, coeff_monomial]
    refine fun a _ d => sum_mem fun d' _ => ?_
    split_ifs
    · exact w759631.w985020 k (c d' a).2
    · exact zero_mem _
  · rw [Finset.forall_mem_image]
    refine linearIndepOn_finset_iff.1 (FixedPoints.linearIndependent_smul_of_linearIndependent
      (v419327 k) w340002 h3) (fun a => eval x (F a)) (funext fun g => ?_)
    have w911673 := congrArg g.1 (hx g⁻¹)
    rw [h5, map_zero, map_sum, map_sum] at w911673
    rw [Finset.sum_apply]
    refine (Finset.sum_congr rfl fun a _ => ?_).trans w911673
    have h7 : ∀ d, g.1 (c d a) = c d a := fun d => (c d a).2 g
    have w376869 : ∀ y, g.1 (g⁻¹.1 y) = y := fun y => g.1.apply_symm_apply y
    simp only [F, map_mul, eval_C, map_sum, eval_monomial, Finsupp.prod, map_prod, map_pow, h7, w376869]
    exact mul_comm _ _

end w242173.K
