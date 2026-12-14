import Mathlib
set_option autoImplicit false

namespace w675311.W.w632733
open MvPolynomial IsLocalRing
variable {σ A B : Type} [CommRing A] [CommRing B]

theorem w857491 {f : MvPolynomial σ A} {d : ℕ} (h : f.IsHomogeneous d) : f ∈ Ideal.span (Set.range (X : σ → MvPolynomial σ A)) ^ d := by
  rw [f.as_sum]
  refine sum_mem fun α a => ?_
  have e : ∑ i ∈ α.support, α i = d := by_contra fun e => mem_support_iff.1 a (h.coeff_eq_zero e)
  rw [monomial_eq, ← e, ← Finset.prod_pow_eq_pow_sum]
  exact Ideal.mul_mem_left _ _ (Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) _)

variable [IsLocalRing A] [Finite σ]

theorem w570589 (J : Ideal (MvPolynomial σ A)) (m : ∀ a ∈ maximalIdeal A, C a ∈ J) (h : ∀ (k : Type) [Field k] (φ : ResidueField A →+* k) (x : σ → k),
    (∀ f ∈ J, eval₂ (φ.comp (residue A)) x f = 0) → x = 0) : ∃ n, ∀ d ≥ n, ∀ f : MvPolynomial σ A, f.IsHomogeneous d → f ∈ J := by
  refine (Ideal.exists_pow_le_of_le_radical_of_fg (I := Ideal.span (Set.range (X : σ → MvPolynomial σ A))) (J := J)
    (Ideal.span_le.2 (Set.range_subset_iff.2 fun l => ?_)) (Submodule.fg_span (Set.finite_range _))).imp
      fun n hn d l f u => hn (Ideal.pow_le_pow_right l (w857491 u))
  rw [Ideal.radical_eq_sInf]
  refine Ideal.mem_sInf.2 fun {P} ⟨l, p⟩ => Ideal.algebraMap_residueField_eq_zero.1 (congrFun (h P.ResidueField
    (Ideal.Quotient.lift _ ((algebraMap (MvPolynomial σ A) P.ResidueField).comp C) fun a u => Ideal.algebraMap_residueField_eq_zero.2 (l (m a u)))
    (algebraMap (MvPolynomial σ A) P.ResidueField ∘ X) fun f u => ?_) _)
  exact (eval₂_comp_left (algebraMap (MvPolynomial σ A) P.ResidueField) C X f).symm.trans (by rw [eval₂_eta]; exact Ideal.algebraMap_residueField_eq_zero.2 (l u))

theorem v044035 [Algebra A B] (I : Ideal (MvPolynomial σ A)) (S : Set σ) (ξ : σ → B) (hI : ∀ f ∈ I, ∀ m, aeval ξ (homogeneousComponent m f) = 0)
    {n : ℕ} (h : ∀ d ≥ n, ∀ f : MvPolynomial σ A, f.IsHomogeneous d → f ∈ Ideal.span ((I ∪ X '' S) ∪ C '' (maximalIdeal A : Set A)))
    (Z : Subring B) (w617143 : ∀ a, algebraMap A B a ∈ Z) (w020316 : ∀ i ∈ S, ξ i ∈ Z) (w209388 : ∀ z ∈ Z, ∃ f : MvPolynomial σ A, aeval ξ f = z) (i : σ) :
    IsIntegral Z (ξ i) := by
  obtain ⟨M, hM⟩ : ∃ M, M = Submodule.span Z ((fun α => aeval ξ (monomial α (1 : A))) '' {α | α.degree ≤ n}) := ⟨_, rfl⟩
  let w961900 : Submodule A B := ⟨M.toAddSubmonoid, fun a b u => (Algebra.smul_def a b).symm ▸ M.smul_mem ⟨_, w617143 a⟩ u⟩
  obtain ⟨V, hV⟩ : ∃ V : ℕ → Submodule A B, ∀ d, V d = (homogeneousSubmodule σ A d).map (aeval ξ).toLinearMap := ⟨_, fun _ => rfl⟩
  have v : ∀ d (f : MvPolynomial σ A), f.IsHomogeneous d → aeval ξ f ∈ V d := fun d f u => hV d ▸ ⟨f, u, rfl⟩
  have low : ∀ d ≤ n, V d ≤ w961900 := fun d l => by
    rw [hV]
    rintro _ ⟨f, u, rfl⟩
    rw [f.as_sum, map_sum]
    refine sum_mem fun α a => ?_
    rw [← mul_one (f.coeff α), ← smul_eq_mul, map_smul, map_smul]
    exact w961900.smul_mem _ (hM.ge (Submodule.subset_span ⟨α, (le_of_eq (by_contra fun e =>
      mem_support_iff.1 a (IsHomogeneous.coeff_eq_zero u e))).trans l, rfl⟩))
  have all : ∀ d, V d ≤ w961900 := fun d => by
    induction d with
    | zero => exact low 0 n.zero_le
    | succ d ih =>
      rcases le_total (d + 1) n with l | l
      · exact low _ l
      have key : ∀ f ∈ Ideal.span ((I ∪ X '' S) ∪ C '' (maximalIdeal A : Set A)), ∀ r,
          aeval ξ (homogeneousComponent (d + 1) (r * f)) ∈ w961900 ⊔ maximalIdeal A • V (d + 1) := fun f u => by
        induction u using Submodule.span_induction with
        | zero => simp
        | add _ _ _ _ p q => exact fun r => by rw [mul_add, map_add, map_add]; exact add_mem (p r) (q r)
        | smul a _ _ p => exact fun r => by rw [smul_eq_mul, ← mul_assoc]; exact p _
        | mem f u =>
          intro r
          rcases u with (u | ⟨j, u, rfl⟩) | ⟨a, u, rfl⟩
          · rw [hI _ (I.mul_mem_left r u)]
            exact zero_mem _
          · induction r using MvPolynomial.induction_on' with
            | add _ _ p q => rw [add_mul, map_add, map_add]; exact add_mem p q
            | monomial α c =>
              have w := isHomogeneous_monomial (d := α) c rfl
              rw [homogeneousComponent_of_mem (w.mul (isHomogeneous_X A j))]
              split_ifs with e
              · rw [map_mul, aeval_X, mul_comm]
                exact Submodule.mem_sup_left (M.smul_mem ⟨_, w020316 j u⟩ (ih (v d _ (Nat.succ_injective e ▸ w))))
              · rw [map_zero]
                exact zero_mem _
          · rw [mul_comm, C_mul', map_smul, map_smul]
            exact Submodule.mem_sup_right (Submodule.smul_mem_smul u (v _ _ (homogeneousComponent_isHomogeneous _ r)))
      refine Submodule.le_of_le_smul_of_le_jacobson_bot (hV _ ▸ (homogeneousSubmodule_fg σ A _).map _) (maximalIdeal_le_jacobson ⊥) fun b u => ?_
      obtain ⟨f, w, rfl⟩ := (hV _).le u
      have := key f (h _ l f w) 1
      rwa [one_mul, homogeneousComponent_of_mem w, if_pos rfl] at this
  let Y : Subalgebra Z B := ⟨(aeval ξ : MvPolynomial σ A →ₐ[A] B).range.toSubsemiring, fun z => w209388 z z.2⟩
  refine IsIntegral.of_mem_of_fg Y ?_ _ ⟨X i, aeval_X ξ i⟩
  rw [show Subalgebra.toSubmodule Y = M from le_antisymm ?_ (hM.trans_le (Submodule.span_le.2 ?_)), hM]
  · exact Submodule.fg_span ((Finsupp.finite_of_degree_le n).image _)
  · rintro _ ⟨f, rfl⟩
    rw [← sum_homogeneousComponent f, map_sum]
    exact sum_mem fun d _ => all d (v d _ (homogeneousComponent_isHomogeneous d f))
  · rintro _ ⟨α, -, rfl⟩
    exact ⟨_, rfl⟩

end w675311.W.w632733
