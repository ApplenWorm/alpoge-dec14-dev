import Mathlib
set_option autoImplicit false
noncomputable section
namespace w258468.w758792.S
open MvPolynomial Set Module IntermediateField
open Fintype (card)

theorem box (ι : Type) [Fintype ι] (N : ℕ) : ∃ V : Finset (ι →₀ ℕ), (∀ β, β ∈ V ↔ ∑ i, β i ≤ N) ∧ V.card = (N + card ι).choose (card ι) := by
  classical
  have m : ∀ γ : Option ι →₀ ℕ, γ ∈ Finset.univ.finsuppAntidiag N ↔ γ none + ∑ i, γ.some i = N := fun γ => by simp [Finset.mem_finsuppAntidiag]
  refine ⟨(Finset.univ.finsuppAntidiag N).image Finsupp.some, fun β => Finset.mem_image.trans ⟨fun ⟨γ, a, b⟩ => b ▸ le_add_self.trans ((m γ).1 a).le,
    fun a => ⟨β.optionElim (N - ∑ i, β i), (m _).2 (by simpa using Nat.sub_add_cancel a), by simp⟩⟩, ?_⟩
  rw [Finset.card_image_of_injOn fun γ a γ' b e => Finsupp.ext fun o => by
    cases o with
    | none => exact add_right_cancel (((m γ).1 a).trans (e ▸ ((m γ').1 b).symm))
    | some i => exact DFunLike.congr_fun e i, Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_option, ← Nat.choose_symm_add]
  congr 1
  omega

theorem w747354 {k K ι : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] (x : ι → K) (g : ι → MvPolynomial ι k) (δ : ℕ) (top : adjoin k (range x) = ⊤)
    (d : ∀ i, (g i).totalDegree ≤ δ) (w465623 : AlgebraicIndependent k fun i => aeval x (g i)) : finrank (adjoin k (range fun i => aeval x (g i))) K ≤ (δ + 1) ^ card ι := not_lt.1 fun l => by
  classical
  obtain ⟨v, w573381⟩ := exists_linearIndependent_of_le_finrank (Nat.succ_le_of_lt l)
  choose P Q e using fun j => (mem_adjoin_range_iff k x (v j)).1 (top.ge trivial)
  have q : ∀ j, aeval x (Q j) ≠ 0 := fun j z => w573381.ne_zero j (by rw [e, z, div_zero])
  obtain ⟨p, hp⟩ : ∃ p : Fin _ → MvPolynomial ι k, LinearIndependent (adjoin k (range fun i => aeval x (g i))) fun j => aeval x (p j) :=
    ⟨fun j => (∏ i ∈ Finset.univ.erase j, Q i) * P j, by
      convert w573381.map' (LinearMap.mulLeft _ (∏ i, aeval x (Q i))) (LinearMap.ker_eq_bot.2 (mul_right_injective₀ (Finset.prod_ne_zero_iff.2 fun i _ => q i))) using 2 with j
      rw [Function.comp_apply, LinearMap.mulLeft_apply, e, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j), mul_assoc, mul_div_cancel₀ _ (q j), map_mul, map_prod]⟩
  obtain ⟨c, hc⟩ := Finite.exists_le fun j => (p j).totalDegree
  obtain ⟨V, v1, v2⟩ := box ι (c + card ι)
  obtain ⟨W, w247127, w187560⟩ := box ι (δ * (c + card ι) + c)
  let y : ι → adjoin k (range fun i => aeval x (g i)) := fun i => ⟨_, subset_adjoin _ _ (mem_range_self i)⟩
  have := linearIndependent_le_span_aux' _ (linearIndependent_smul (((basisMonomials ι k).linearIndependent.map' (aeval y).toLinearMap
    (LinearMap.ker_eq_bot.2 (AlgebraicIndependent.of_comp (val _) w465623))).comp (Subtype.val : V → _) Subtype.val_injective) hp) (W.image fun β => β.prod fun i e => x i ^ e)
    (range_subset_iff.2 fun ⟨β, j⟩ => by
      have a : ((∏ i, g i ^ β.1 i) * p j).totalDegree ≤ δ * (c + card ι) + c := (totalDegree_mul _ _).trans (add_le_add ((totalDegree_finsetProd _ _).trans
        ((Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (d i))).trans (by rw [← Finset.sum_mul, mul_comm]; exact Nat.mul_le_mul_left _ ((v1 _).1 β.2)))) (hc j))
      show aeval y (basisMonomials ι k β) • aeval x (p j) ∈ Submodule.span _ _
      rw [show aeval y (basisMonomials ι k β) • aeval x (p j) = aeval x ((∏ i, g i ^ β.1 i) * p j) by
        simp only [coe_basisMonomials, aeval_monomial, Finsupp.prod_pow, map_one, one_mul, Algebra.smul_def, map_mul, map_prod, map_pow]; rfl,
        as_sum (_ * _), map_sum]
      refine Submodule.sum_mem _ fun γ m => ?_
      rw [aeval_monomial, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem _ ((w247127 γ).2 ((Finsupp.sum_fintype γ (fun _ e => e) fun _ => rfl).ge.trans ((le_totalDegree m).trans a))))))
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Finset.coe_sort_coe] at this
  have := Nat.mul_le_mul_left (card ι).factorial (this.trans Finset.card_image_le)
  rw [v2, w187560, ← mul_assoc, ← Nat.ascFactorial_eq_factorial_mul_choose, ← Nat.ascFactorial_eq_factorial_mul_choose] at this
  refine ((Nat.mul_le_mul_right _ (Nat.pow_succ_le_ascFactorial _ _)).trans (this.trans (Nat.ascFactorial_le_pow_add _ _))).not_gt ?_
  rw [Nat.mul_succ, ← mul_pow]
  exact (Nat.pow_le_pow_left (by nlinarith) _).trans_lt (Nat.lt_add_of_pos_right (by positivity))
end w258468.w758792.S
