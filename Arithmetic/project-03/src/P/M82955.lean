module
public import P.M77800

@[expose] public section

noncomputable section
namespace w387988.w898504.w353198.w148971
open Finset NumberField IsDedekindDomain Module
open scoped Classical

variable (K' K : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K' K]

def v586620 (q : HeightOneSpectrum (𝓞 K)) : HeightOneSpectrum (𝓞 K') where
  asIdeal := q.asIdeal.under (𝓞 K')
  isPrime := inferInstance
  ne_bot := Ideal.IsIntegral.under_ne_bot (𝓞 K') q.ne_bot

omit [NumberField K] [NumberField K'] in
theorem w819949 (q : HeightOneSpectrum (𝓞 K)) : q.asIdeal.LiesOver (v586620 K' K q).asIdeal := ⟨rfl⟩

attribute [local instance] w819949

theorem w844979 (q : HeightOneSpectrum (𝓞 K)) (x : K') :
    v121985 q (algebraMap K' K x) = (q.asIdeal.ramificationIdx (𝓞 K') : ℤ) * v121985 (v586620 K' K q) x := by
  rw [v121985, v121985, ← HeightOneSpectrum.valuation_liesOver K (v586620 K' K q) q x, WithZero.log_pow,
    Ideal.ramificationIdx'_eq_ramificationIdx (v586620 K' K q).asIdeal q.asIdeal (v586620 K' K q).ne_bot,
    nsmul_eq_mul]
  ring

theorem w262823 (q : HeightOneSpectrum (𝓞 K)) :
    w370835 q = (q.asIdeal.inertiaDeg (𝓞 K') : ℝ) * w370835 (v586620 K' K q) := by
  rw [w370835, w370835, ← Ideal.absNorm_pow_inertiaDeg (v586620 K' K q).asIdeal q.asIdeal, Nat.cast_pow,
    Real.log_pow]

omit [NumberField K] in
theorem w694269 (p : HeightOneSpectrum (𝓞 K')) : ∃ q, v586620 K' K q = p := by
  have : p.asIdeal.IsMaximal := p.isMaximal
  obtain ⟨Q, hQ, hQp⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) p.asIdeal
  have w713276 : Q ≠ ⊥ := by
    rintro rfl
    exact p.ne_bot (by rw [hQp.over, Ideal.under_def, Ideal.comap_bot_of_injective _
      (FaithfulSMul.algebraMap_injective _ _)])
  exact ⟨⟨Q, hQ.isPrime, w713276⟩, HeightOneSpectrum.ext hQp.over.symm⟩

theorem w247262 (p : HeightOneSpectrum (𝓞 K'))
    (T : Finset (HeightOneSpectrum (𝓞 K))) (hT : ∀ q ∈ T, v586620 K' K q = p) :
    ∑ q ∈ T, q.asIdeal.ramificationIdx (𝓞 K') * q.asIdeal.inertiaDeg (𝓞 K') ≤ finrank K' K := by
  set g : Ideal (𝓞 K) → ℕ := fun I => I.ramificationIdx (𝓞 K') * I.inertiaDeg (𝓞 K')
  have hinj : Set.InjOn (fun q : HeightOneSpectrum (𝓞 K) => q.asIdeal) T :=
    fun a _ b _ h => HeightOneSpectrum.ext h
  have hsub : T.image (fun q => q.asIdeal) ⊆ (p.asIdeal.primesOver (𝓞 K)).toFinset := by
    intro I hI
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hI
    rw [Set.mem_toFinset]
    refine ⟨q.isPrime, ⟨?_⟩⟩
    rw [← hT q hq]
    rfl
  have w446516 : ∑ I ∈ (p.asIdeal.primesOver (𝓞 K)).toFinset, g I = finrank K' K := by
    rw [IsFractionRing.finrank_eq (𝓞 K') K' (𝓞 K) K,
      ← Ideal.sum_ramification_inertia_eq_finrank p.asIdeal (𝓞 K)]
    exact Finset.sum_subtype _ (fun _ => Set.mem_toFinset) g
  calc ∑ q ∈ T, q.asIdeal.ramificationIdx (𝓞 K') * q.asIdeal.inertiaDeg (𝓞 K')
      = ∑ I ∈ T.image (fun q => q.asIdeal), g I := (Finset.sum_image (f := g) hinj).symm
    _ ≤ ∑ I ∈ (p.asIdeal.primesOver (𝓞 K)).toFinset, g I :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
    _ = finrank K' K := w446516

theorem w904187 : ∃ (u : HeightOneSpectrum (𝓞 K) → HeightOneSpectrum (𝓞 K'))
    (e f : HeightOneSpectrum (𝓞 K) → ℕ), (∀ q, 0 < e q) ∧ (∀ q, 0 < f q) ∧
    (∀ q (x : K'), v121985 q (algebraMap K' K x) = e q * v121985 (u q) x) ∧
    (∀ q, w370835 q = f q * w370835 (u q)) ∧ (∀ p, ∃ q, u q = p) ∧
    ∀ p (T : Finset (HeightOneSpectrum (𝓞 K))), (∀ q ∈ T, u q = p) →
      ∑ q ∈ T, e q * f q ≤ finrank K' K :=
  ⟨v586620 K' K, fun q => q.asIdeal.ramificationIdx (𝓞 K'), fun q => q.asIdeal.inertiaDeg (𝓞 K'),
    fun q => Ideal.ramificationIdx_pos q.asIdeal (𝓞 K'), fun q => Ideal.inertiaDeg_pos q.asIdeal (𝓞 K'),
    w844979 K' K, w262823 K' K, w694269 K' K, w247262 K' K⟩

end w387988.w898504.w353198.w148971
