import P.M49963
import P.M76739

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section w491324

variable {K : Type} [Field K] {σ : Type}

theorem w171055 {V : ValuationSubring K} {γ : V.ValueGroup}
    {P : (σ →₀ ℕ) → MvPolynomial σ K} {φ : MvPolynomial σ K} (h : φ ∈ v509008 V γ (Set.range P)) :
    ∃ c : (σ →₀ ℕ) →₀ K, (∀ β, V.valuation (c β) ≤ γ) ∧ φ = c.sum fun β a => a • P β := by
  induction h using AddSubgroup.closure_induction with
  | mem _ h =>
    obtain ⟨a, _, ⟨β, rfl⟩, ha, rfl⟩ := h
    refine ⟨Finsupp.single β a, fun β' => ?_, by simp [Finsupp.sum_single_index]⟩
    rw [Finsupp.single_apply]
    split_ifs <;> simp [ha]
  | zero => exact ⟨0, by simp, by simp⟩
  | add _ _ _ _ h h' =>
    obtain ⟨c, hc, rfl⟩ := h
    obtain ⟨c', hc', rfl⟩ := h'
    refine ⟨c + c', fun β => ?_, ?_⟩
    · simpa using V.valuation.map_add_le (hc β) (hc' β)
    · rw [Finsupp.sum_add_index' (h := fun β a => a • P β) (fun _ => zero_smul _ _)
        (fun _ _ _ => add_smul _ _ _)]
  | neg _ _ h =>
    obtain ⟨c, hc, rfl⟩ := h
    refine ⟨-c, fun β => by simpa using hc β, ?_⟩
    rw [Finsupp.sum_neg_index (h := fun β a => a • P β) (fun _ => zero_smul _ _)]
    simp [Finsupp.sum, neg_smul, Finset.sum_neg_distrib]

theorem w719093 (o : w078915 σ) {P : (σ →₀ ℕ) → MvPolynomial σ K}
    (h1 : ∀ β d, (P β).coeff d ≠ 0 → o.toSyn d ≤ o.toSyn β) (h2 : ∀ β, (P β).coeff β ≠ 0)
    (c : (σ →₀ ℕ) →₀ K) (α : σ →₀ ℕ)
    (hα : ∀ β, α ≺[o] β → (c.sum fun β a => a • P β).coeff β = 0) :
    (c.sum fun β a => a • P β).coeff α = c α * (P α).coeff α := by
  have hcoeff : ∀ d, (c.sum fun β a => a • P β).coeff d =
      ∑ β ∈ c.support, c β * (P β).coeff d := by
    intro d
    simp [Finsupp.sum]
  have hle : ∀ β ∈ c.support, o.toSyn β ≤ o.toSyn α := by
    by_contra w713276
    push Not at w713276
    obtain ⟨β₀, hβ₀, hlt⟩ := w713276
    obtain ⟨β₁, hβ₁, hmax⟩ := c.support.exists_max_image o.toSyn ⟨β₀, hβ₀⟩
    have hz := hα β₁ (lt_of_lt_of_le hlt (hmax β₀ hβ₀))
    rw [hcoeff, Finset.sum_eq_single β₁] at hz
    · exact mul_ne_zero (Finsupp.mem_support_iff.mp hβ₁) (h2 β₁) hz
    · intro β hβ w713276
      have h0 : (P β).coeff β₁ = 0 := by
        by_contra h
        exact w713276 (o.toSyn.injective (le_antisymm (hmax β hβ) (h1 β β₁ h)))
      rw [h0, mul_zero]
    · intro h
      exact absurd hβ₁ h
  rw [hcoeff, Finset.sum_eq_single α]
  · intro β hβ w713276
    have h0 : (P β).coeff α = 0 := by
      by_contra h
      exact w713276 (o.toSyn.injective (le_antisymm (hle β hβ) (h1 β α h)))
    rw [h0, mul_zero]
  · intro h
    rw [Finsupp.notMem_support_iff.mp h, zero_mul]

variable {W : Type} [AddCommGroup W] [Module K W] [Fintype σ]

theorem w350507 (e : Basis σ K W) (w : W) (d : σ →₀ ℕ) :
    (v957874 e w).coeff d = ∑ j, e.repr w j * if Finsupp.single j 1 = d then 1 else 0 := by
  simp only [v957874, Basis.constr_apply_fintype, Basis.equivFun_apply, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_smul, MvPolynomial.coeff_X, smul_eq_mul]

theorem w423401 (e : Basis σ K W) (w : W) (i : σ) :
    (v957874 e w).coeff (Finsupp.single i 1) = e.repr w i := by
  rw [w350507]
  simp [Finsupp.single_left_inj one_ne_zero]

theorem w527596 (o : w078915 σ) (e : Basis σ K W) (w : W) (i : σ)
    (h0 : ∀ j, w790937 o i j → e.repr w j = 0) (hu : e.repr w i ≠ 0) :
    o.degree (v957874 e w) = Finsupp.single i 1 := by
  apply o.toSyn.injective
  apply le_antisymm
  · rw [o.degree_le_iff]
    intro d hd
    rw [MvPolynomial.mem_support_iff, w350507] at hd
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
    by_cases hdj : Finsupp.single j 1 = d
    · subst hdj
      rcases eq_or_ne j i with rfl | hji
      · exact le_rfl
      · rcases w790937.v333875 o hji with h | h
        · exact le_of_lt h
        · exact absurd (by rw [h0 j h, zero_mul]) hj
    · exact absurd (by simp [hdj]) hj
  · apply o.le_degree
    rw [MvPolynomial.mem_support_iff, w423401]
    exact hu

end w491324

theorem w121694 : w326747 := by
  intro hF L Ω K _ _ _ _ _ t x hL hx W σ _ _ _ o G e M hC V hV m D φ hφ α hα
  have := hx.closed
  obtain ⟨w, hw, hgen⟩ := hF L Ω K t x hL hx W σ o G e M hC V hV
  have hu : ∀ i, e.repr (w i) i ≠ 0 := fun i h =>
    w781220 (M i) V (by rw [← (hw i).2.2, h, map_zero])
  have w795580 : ∀ i, o.degree (v957874 e (w i)) = Finsupp.single i 1 := fun i =>
    w527596 o e (w i) i (hw i).2.1 (hu i)
  have w029106 : ∀ i, v957874 e (w i) ≠ 0 := fun i h => by
    have := w423401 e (w i) i
    rw [h] at this
    simp at this
    exact hu i this.symm
  set P : (σ →₀ ℕ) → MvPolynomial σ K := fun β => ∏ i, v957874 e (w i) ^ β i with hP
  have hPdeg : ∀ β, o.degree (P β) = β := by
    intro β
    rw [hP, o.degree_prod (fun i _ => pow_ne_zero _ (w029106 i))]
    simp_rw [o.degree_pow, w795580]
    ext j
    simp
  have hPc : ∀ β, (P β).coeff β = ∏ i, e.repr (w i) i ^ β i := by
    intro β
    have h := o.leadingCoeff_prod_of_mem_nonZeroDivisors (s := Finset.univ)
      (P := fun i => v957874 e (w i) ^ β i) (fun i _ => by
        rw [o.leadingCoeff_pow]
        refine mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ ?_)
        rw [MonomialOrder.leadingCoeff, w795580, w423401]
        exact hu i)
    have h' : o.leadingCoeff (P β) = (P β).coeff β := by
      rw [MonomialOrder.leadingCoeff, hPdeg]
    rw [← h', hP]
    simp only at h ⊢
    rw [h]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [o.leadingCoeff_pow, MonomialOrder.leadingCoeff, w795580, w423401]
  have h1 : ∀ β d, (P β).coeff d ≠ 0 → o.toSyn d ≤ o.toSyn β := fun β d h => by
    have := o.le_degree (MvPolynomial.mem_support_iff.mpr h)
    rwa [hPdeg] at this
  have h2 : ∀ β, (P β).coeff β ≠ 0 := fun β => by
    rw [hPc]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hu i)
  have hR : ∀ g ∈ (G : Set W), v957874 e g ∈ v509008 V 1 (Set.range fun i => v957874 e (w i)) := by
    intro g hg
    obtain ⟨c, hc, rfl⟩ := hgen g (w033197 hg)
    rw [map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_smul]
    exact w524130 ⟨i, rfl⟩ ((V.valuation_le_one_iff _).mpr (hc i))
  have w323202 : ∀ β i, P β * v957874 e (w i) = P (β + Finsupp.single i 1) := by
    intro β i
    simp only [hP, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [Ne.symm hj])
      (by simp)]
    simp
  have hT : ∀ n, ∀ p ∈ (v957874 e '' (G : Set W)) ^ n, p ∈ v509008 V 1 (Set.range P) := by
    intro n
    induction n with
    | zero =>
      intro p hp
      rw [pow_zero, Set.mem_one] at hp
      subst hp
      exact w033197 ⟨0, by simp [hP]⟩
    | succ n ih =>
      intro p hp
      rw [pow_succ] at hp
      obtain ⟨a, ha, b, hb, rfl⟩ := hp
      obtain ⟨g, hg, rfl⟩ := hb
      refine w797159 (by rw [mul_one]) ?_ (v617376 (ih a ha) (hR g hg))
      rintro _ ⟨_, ⟨β, rfl⟩, _, ⟨i, rfl⟩, rfl⟩
      exact ⟨_, (w323202 β i).symm⟩
  have hφ' : φ ∈ v509008 V (v115716 D V * 1) (Set.range P) := w909118 (hT m) hφ
  obtain ⟨c, hc, rfl⟩ := w171055 hφ'
  rw [w719093 o h1 h2 c α hα, map_mul, hPc, map_prod, w962835, w622667]
  simp_rw [map_pow, (hw _).2.2]
  rw [mul_comm (∏ i, _)]
  exact mul_le_mul' (by simpa using hc α) le_rfl

end w439130.w893729.w657597
