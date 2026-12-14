import Mathlib

set_option autoImplicit false
namespace w675311.w675025
open MvPolynomial
open scoped TensorProduct
variable {E Ω R R' σ : Type} [Field E] [Field Ω] [Field R] [Field R'] [Algebra E Ω] [Algebra E R] [Algebra E R'] [Algebra Ω R'] [IsScalarTower E Ω R']
theorem v957874 (j : R →ₐ[E] R') (h : ∀ (ι : Type) (ψ : ι → R), LinearIndependent E ψ → LinearIndependent Ω (j ∘ ψ)) {α : Type} (s : Finset α) (c : α → Ω) (v : α → R)
    (z : ∑ a ∈ s, c a • j (v a) = 0) (π : Ω →ₗ[E] E) : ∑ a ∈ s, π (c a) • v a = 0 := by
  let b := Module.Free.chooseBasis E R
  have inj : Function.Injective (j.toLinearMap.liftBaseChange Ω) := LinearMap.injective_of_linearIndependent (b.baseChange Ω).span_eq (by
    convert h _ b b.linearIndependent using 1
    exact funext fun i => by simp)
  have e : ∑ a ∈ s, c a ⊗ₜ[E] v a = 0 := inj (by simpa using z)
  simpa using congrArg (fun t => TensorProduct.lid E R (π.rTensor R t)) e
theorem v105279 (j : R →ₐ[E] R') (h : ∀ (ι : Type) (ψ : ι → R), LinearIndependent E ψ → LinearIndependent Ω (j ∘ ψ)) (y : σ → R) (f : MvPolynomial σ Ω) (z : aeval (j ∘ y) f = 0)
    (I : Ideal (MvPolynomial σ Ω)) (hI : ∀ g : MvPolynomial σ E, g.support ⊆ f.support → aeval y g = 0 → map (algebraMap E Ω) g ∈ I) : f ∈ I := by
  classical
  let b := Module.Free.chooseBasis E Ω
  have co : ∀ i α, (∑ β ∈ f.support, monomial β (b.coord i (f.coeff β))).coeff α = b.repr (f.coeff α) i := fun i α => by
    simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq']
    split_ifs with m
    · rfl
    · simp [notMem_support_iff.1 m]
  have e : f = ∑ i ∈ f.support.biUnion fun α => (b.repr (f.coeff α)).support, C (b i) * map (algebraMap E Ω) (∑ β ∈ f.support, monomial β (b.coord i (f.coeff β))) := by
    ext α
    rw [coeff_sum]
    simp only [coeff_C_mul, coeff_map, co]
    refine (b.linearCombination_repr _).symm.trans ((Finsupp.linearCombination_apply _ _).trans ((Finsupp.sum_of_support_subset (b.repr (f.coeff α)) (fun i m => Finset.subset_biUnion_of_mem
      (fun α => (b.repr (f.coeff α)).support) ((mem_support_iff (p := f)).2 fun q : f.coeff α = 0 => by simp [q] at m) m) (fun i (a : E) => a • b i) fun _ _ => zero_smul _ _).trans ?_))
    exact Finset.sum_congr rfl fun i _ => (Algebra.smul_def _ _).trans (mul_comm _ _)
  rw [e]
  refine I.sum_mem fun i _ => I.mul_mem_left _ (hI _ (fun α m => mem_support_iff.2 fun q => mem_support_iff.1 m (by rw [co, q]; simp)) ?_)
  rw [map_sum, ← v957874 j h f.support f.coeff (fun β => β.prod fun s n => y s ^ n) ?_ (b.coord i)]
  · exact Finset.sum_congr rfl fun β _ => by rw [aeval_monomial, Algebra.smul_def]
  · rw [← z, aeval_def, eval₂_eq]
    exact Finset.sum_congr rfl fun β _ => by simp [Algebra.smul_def, Finsupp.prod]
theorem v469795 (j : R →ₐ[E] R') (h : ∀ (ι : Type) (ψ : ι → R), LinearIndependent E ψ → LinearIndependent Ω (j ∘ ψ)) [Finite σ] {y : σ → R} (tb : IsTranscendenceBasis E y)
    (e : Algebra.trdeg Ω R' = Algebra.trdeg E R) : IsTranscendenceBasis Ω (j ∘ y) :=
  (algebraicIndependent_iff.2 fun f z => v105279 j h y f z ⊥ fun g _ q => by rw [tb.1.eq_zero_of_aeval_eq_zero g q, map_zero]; rfl).isTranscendenceBasis_of_trdeg_le_of_finite
    (e.trans tb.cardinalMk_eq_trdeg.symm).le
theorem top (j : R →ₐ[E] R') {y : σ → R} (t : IntermediateField.adjoin E (Set.range y) = ⊤) (t' : IntermediateField.adjoin Ω (Set.range j) = ⊤) :
    IntermediateField.adjoin Ω (Set.range (j ∘ y)) = ⊤ :=
  top_le_iff.1 (t'.ge.trans (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun _ =>
    (IntermediateField.adjoin_le_iff (T := ((IntermediateField.adjoin Ω (Set.range (j ∘ y))).restrictScalars E).comap j)).2
      (Set.range_subset_iff.2 fun i => IntermediateField.subset_adjoin Ω _ ⟨i, rfl⟩) (t.ge trivial))))
theorem ev (j : R →ₐ[E] R') (y : σ → R) (g : MvPolynomial σ E) : aeval (j ∘ y) (map (algebraMap E Ω) g) = j (aeval y g) := by
  rw [aeval_map_algebraMap]
  exact (comp_aeval_apply y j g).symm
end w675311.w675025
