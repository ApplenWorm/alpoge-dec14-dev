module
public import Mathlib

@[expose] public section

noncomputable section
namespace w387988.w898504.w353198.w815615
open Finset NumberField IsDedekindDomain Module
open scoped Classical

section Embeddings
variable {L : Type} [Field L] [NumberField L]

private lemma w097252 (g : InfinitePlace L → ℝ) :
    ∑ w : InfinitePlace L, (w.mult : ℝ) * g w = ∑ ψ : L →+* ℂ, g (InfinitePlace.mk ψ) := by
  classical
  rw [← Finset.univ.sum_fiberwise (fun ψ : L →+* ℂ => InfinitePlace.mk ψ)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => g w) (fun ψ hψ => by rw [(Finset.mem_filter.1 hψ).2]),
    Finset.sum_const, nsmul_eq_mul, InfinitePlace.card_filter_mk_eq]

private lemma w568755 {y : L} (hy : y ≠ 0) :
    (Function.support fun q : HeightOneSpectrum (𝓞 L) =>
      (FinitePlace.equivHeightOneSpectrum.symm q y).posLog).Finite := by
  refine Set.Finite.subset
    (Set.Finite.preimage FinitePlace.equivHeightOneSpectrum.symm.injective.injOn
      (FinitePlace.hasFiniteMulSupport hy)) fun q hq => ?_
  simp only [Set.mem_preimage, Function.mem_mulSupport]
  intro h1
  exact hq (by simp [h1])

end Embeddings

variable (K' K : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K' K]

private lemma w396169 (σ : K' →+* ℂ) :
    #{ψ : K →+* ℂ | ψ.comp (algebraMap K' K) = σ} = finrank K' K := by
  classical
  let : Algebra K' ℂ := σ.toAlgebra
  rw [← AlgHom.card K' K ℂ, ← Finset.card_univ]
  symm
  refine Finset.card_nbij (fun f : K →ₐ[K'] ℂ => (f : K →+* ℂ)) (fun f _ => ?_)
    AlgHom.coe_ringHom_injective.injOn (fun ψ hψ => ?_)
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, RingHom.ext fun r => ?_⟩
    simp [RingHom.algebraMap_toAlgebra]
  · have hψ' := (Finset.mem_filter.1 (Finset.mem_coe.1 hψ)).2
    refine ⟨⟨ψ, fun r => ?_⟩, Finset.mem_coe.2 (Finset.mem_univ _), rfl⟩
    rw [RingHom.algebraMap_toAlgebra, ← hψ']
    rfl

private lemma w363339 (G : (K' →+* ℂ) → ℝ) :
    ∑ ψ : K →+* ℂ, G (ψ.comp (algebraMap K' K)) = finrank K' K * ∑ σ : K' →+* ℂ, G σ := by
  classical
  rw [← Finset.univ.sum_fiberwise (fun ψ : K →+* ℂ => ψ.comp (algebraMap K' K)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => G σ) (fun ψ hψ => by rw [(Finset.mem_filter.1 hψ).2]),
    Finset.sum_const, nsmul_eq_mul, w396169]

private lemma w825679 (x : K') :
    ∑ w : InfinitePlace K, (w.mult : ℝ) * (w (algebraMap K' K x)).posLog =
      finrank K' K * ∑ v : InfinitePlace K', (v.mult : ℝ) * (v x).posLog := by
  rw [w097252 (fun w => (w (algebraMap K' K x)).posLog),
    w097252 (fun v => (v x).posLog)]
  simp only [InfinitePlace.apply]
  exact w363339 K' K (fun σ => (‖σ x‖).posLog)

omit [NumberField K] [NumberField K'] in
private lemma w819949 (q : HeightOneSpectrum (𝓞 K)) :
    q.asIdeal.LiesOver (HeightOneSpectrum.under (𝓞 K') q).asIdeal :=
  ⟨HeightOneSpectrum.under_asIdeal _ q⟩

private lemma w187021 (p : HeightOneSpectrum (𝓞 K'))
    (T : Finset (HeightOneSpectrum (𝓞 K))) (hT : ∀ q, HeightOneSpectrum.under (𝓞 K') q = p → q ∈ T) :
    ∑ q ∈ T with HeightOneSpectrum.under (𝓞 K') q = p,
      q.asIdeal.ramificationIdx (𝓞 K') * q.asIdeal.inertiaDeg (𝓞 K') = finrank K' K := by
  classical
  have := p.isMaximal
  let : Fintype (p.asIdeal.primesOver (𝓞 K)) :=
    IsDedekindDomain.instFintypeElemIdealPrimesOver p.asIdeal (𝓞 K)
  rw [IsFractionRing.finrank_eq (𝓞 K') K' (𝓞 K) K,
    ← Ideal.sum_ramification_inertia_eq_finrank p.asIdeal (𝓞 K)]
  refine Finset.sum_bij
    (fun q hq => (⟨q.asIdeal, q.isPrime,
      (Finset.mem_filter.1 hq).2 ▸ w819949 K' K q⟩ : p.asIdeal.primesOver (𝓞 K)))
    (fun _ _ => Finset.mem_univ _) (fun q₁ _ q₂ _ h => HeightOneSpectrum.ext (congrArg Subtype.val h))
    (fun Q _ => ?_) (fun q _ => rfl)
  have hQ := Q.2
  let q : HeightOneSpectrum (𝓞 K) := ⟨Q.1, hQ.1, Ideal.ne_bot_of_mem_primesOver p.ne_bot hQ⟩
  have hq : HeightOneSpectrum.under (𝓞 K') q = p := by
    ext1
    rw [HeightOneSpectrum.under_asIdeal]
    exact hQ.2.over.symm
  exact ⟨q, Finset.mem_filter.2 ⟨hT q hq, hq⟩, rfl⟩

private lemma w097950 (q : HeightOneSpectrum (𝓞 K)) (x : K') :
    (FinitePlace.equivHeightOneSpectrum.symm q (algebraMap K' K x)).posLog =
      (q.asIdeal.ramificationIdx (𝓞 K') * q.asIdeal.inertiaDeg (𝓞 K') : ℕ) *
        (FinitePlace.equivHeightOneSpectrum.symm (HeightOneSpectrum.under (𝓞 K') q) x).posLog := by
  have := w819949 K' K q
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap (HeightOneSpectrum.under (𝓞 K') q) q x,
    Real.posLog_pow]

private lemma w917907 (x : K') :
    ∑ᶠ w : FinitePlace K, (w (algebraMap K' K x)).posLog =
      finrank K' K * ∑ᶠ v : FinitePlace K', (v x).posLog := by
  classical
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  set G : HeightOneSpectrum (𝓞 K') → ℝ := fun p => (FinitePlace.equivHeightOneSpectrum.symm p x).posLog
    with hG
  set c : HeightOneSpectrum (𝓞 K) → ℕ :=
    fun q => q.asIdeal.ramificationIdx (𝓞 K') * q.asIdeal.inertiaDeg (𝓞 K') with hc
  have hc0 : ∀ q, (c q : ℝ) ≠ 0 := fun q => by
    exact_mod_cast (Nat.mul_pos (q.asIdeal.ramificationIdx_pos (𝓞 K'))
      (q.asIdeal.inertiaDeg_pos (𝓞 K'))).ne'
  have w990265 : (fun q : HeightOneSpectrum (𝓞 K) =>
      (FinitePlace.equivHeightOneSpectrum.symm q (algebraMap K' K x)).posLog) =
      fun q => (c q : ℝ) * G (HeightOneSpectrum.under (𝓞 K') q) :=
    funext fun q => w097950 K' K q x
  have w556767 : (Function.support G).Finite := w568755 hx
  have w412357 := w568755 (L := K) ((map_ne_zero (algebraMap K' K)).2 hx)
  rw [w990265] at w412357
  rw [← finsum_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := K)).symm
      (f := fun w : FinitePlace K => (w (algebraMap K' K x)).posLog),
    ← finsum_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := K')).symm
      (f := fun w : FinitePlace K' => (w x).posLog)]
  rw [w990265, ← hG, finsum_eq_sum_of_support_subset _ w412357.coe_toFinset.ge,
    finsum_eq_sum_of_support_subset _ w556767.coe_toFinset.ge]
  rw [← Finset.sum_fiberwise_of_maps_to (s := w412357.toFinset) (t := w556767.toFinset)
    (g := HeightOneSpectrum.under (𝓞 K')) (fun q hq => ?_), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.sum_congr rfl (g := fun q => (c q : ℝ) * G p)
      (fun q hq => by rw [(Finset.mem_filter.1 hq).2]), ← Finset.sum_mul]
    congr 1
    have hp' : G p ≠ 0 := (Set.Finite.mem_toFinset _).1 hp
    exact_mod_cast w187021 K' K p w412357.toFinset fun q hq =>
      (Set.Finite.mem_toFinset _).2 (mul_ne_zero (hc0 q) (hq ▸ hp'))
  · exact (Set.Finite.mem_toFinset _).2 (right_ne_zero_of_mul ((Set.Finite.mem_toFinset _).1 hq))

theorem w995114 (x : K') :
    Height.logHeight₁ (algebraMap K' K x) = finrank K' K * Height.logHeight₁ x := by
  rw [NumberField.logHeight₁_eq, NumberField.logHeight₁_eq, w825679,
    w917907, mul_add]

end w387988.w898504.w353198.w815615
