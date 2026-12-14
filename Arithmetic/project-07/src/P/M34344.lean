module
public import P.M88718

@[expose] public section

noncomputable section
namespace w439130.v648205.w626428
namespace w300425
open MvPolynomial

theorem w464220 {L : Type*} [CommRing L] [Algebra ℚ L] (p : Polynomial ℚ)
    (hp : p.Monic) (h2 : p.natDegree = 2) (x : L) :
    Polynomial.aeval x p =
      x ^ 2 + algebraMap ℚ L (p.coeff 1) * x + algebraMap ℚ L (p.coeff 0) := by
  have h : p.coeff 2 = 1 := by rw [← h2]; exact hp.coeff_natDegree
  rw [Polynomial.aeval_eq_sum_range, h2]
  simp [Finset.sum_range_succ, h, Algebra.smul_def]
  ring

theorem w101649 (a : ℝ) (ha : (minpoly ℚ a).natDegree = 2) :
    ∃ (K : IntermediateField ℚ ℝ) (τ : K →+* K) (α α' : K), (α : ℝ) = a ∧ α ≠ α' ∧ τ α = α' ∧
      (∀ x, τ (τ x) = x) ∧ (∀ x, τ x = x → x ∈ Set.range (algebraMap ℚ K)) ∧
      α + α' = -algebraMap ℚ K ((minpoly ℚ a).coeff 1) ∧
      α * α' = algebraMap ℚ K ((minpoly ℚ a).coeff 0) := by
  have hint : IsIntegral ℚ a := by
    by_contra h
    rw [minpoly.eq_zero h] at ha
    simp at ha
  have w295639 : (minpoly ℚ a).Monic := minpoly.monic hint
  set p := minpoly ℚ a with w008784
  let pb := IntermediateField.adjoin.powerBasis hint
  set α : IntermediateField.adjoin ℚ {a} := IntermediateField.AdjoinSimple.gen ℚ a with w232351
  have hgen : pb.gen = α := IntermediateField.adjoin.powerBasis_gen hint
  have w159613 : minpoly ℚ pb.gen = p := by rw [hgen]; exact IntermediateField.minpoly_gen ℚ a
  set β : IntermediateField.adjoin ℚ {a} := algebraMap ℚ _ (p.coeff 1) with hβ
  set γ : IntermediateField.adjoin ℚ {a} := algebraMap ℚ _ (p.coeff 0) with hγ
  have w432456 : α ^ 2 + β * α + γ = 0 := by
    have := IntermediateField.aeval_gen_minpoly ℚ a
    rwa [← w008784, w464220 p w295639 ha] at this
  set α' : IntermediateField.adjoin ℚ {a} := -β - α with hα'
  have w341358 : Polynomial.aeval α' (minpoly ℚ pb.gen) = 0 := by
    rw [w159613, w464220 p w295639 ha, hα']
    linear_combination w432456
  let σ := pb.lift α' w341358
  have w979449 : σ α = α' := by rw [← hgen]; exact pb.lift_gen α' w341358
  have w319248 : σ β = β := σ.commutes _
  have w466155 : σ.comp σ = AlgHom.id ℚ _ := by
    apply pb.algHom_ext
    rw [AlgHom.comp_apply, hgen, w979449, hα', map_sub, map_neg, w319248, w979449, AlgHom.id_apply, hα']
    ring
  have w713276 : α ≠ α' := by
    intro h
    have h1 : α = algebraMap ℚ (IntermediateField.adjoin ℚ {a}) (-(p.coeff 1) / 2) := by
      rw [map_div₀, map_neg (algebraMap ℚ _) (p.coeff 1), ← hβ, map_ofNat (algebraMap ℚ _) 2]
      rw [hα'] at h
      linear_combination h / 2
    have h2 : a = algebraMap ℚ ℝ (-(p.coeff 1) / 2) := by
      rw [← IntermediateField.AdjoinSimple.algebraMap_gen ℚ a, ← w232351, h1,
        ← IsScalarTower.algebraMap_apply]
    rw [w008784, h2, minpoly.eq_X_sub_C, Polynomial.natDegree_X_sub_C] at ha
    norm_num at ha
  refine ⟨IntermediateField.adjoin ℚ {a}, σ.toRingHom, α, α', ?_, w713276, w979449, ?_, ?_, ?_, ?_⟩
  · exact IntermediateField.AdjoinSimple.algebraMap_gen ℚ a
  · intro x
    exact congrArg (fun f => f x) w466155
  · intro x hx
    obtain ⟨f, hf, rfl⟩ := pb.exists_eq_aeval x
    have hdim : pb.dim = 2 := by rw [IntermediateField.adjoin.powerBasis_dim]; exact ha
    have hf1 : f.natDegree ≤ 1 := by omega
    have hfx : f = Polynomial.C (f.coeff 1) * Polynomial.X + Polynomial.C (f.coeff 0) :=
      Polynomial.eq_X_add_C_of_natDegree_le_one hf1
    have hx' : σ (Polynomial.aeval pb.gen f) = Polynomial.aeval pb.gen f := hx
    rw [PowerBasis.lift_aeval, hgen, hfx] at hx'
    simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at hx'
    have hc : algebraMap ℚ (IntermediateField.adjoin ℚ {a}) (f.coeff 1) * (α - α') = 0 := by
      linear_combination -hx'
    rcases mul_eq_zero.mp hc with h | h
    · refine ⟨f.coeff 0, ?_⟩
      rw [hfx]
      simp [h]
    · exact absurd (sub_eq_zero.mp h) w713276
  · rw [hα']; ring
  · rw [hα']; linear_combination -w432456

end w300425
end w439130.v648205.w626428
