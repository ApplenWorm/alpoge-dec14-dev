module
public import P.M54826

@[expose] public section

noncomputable section

namespace w439130.w611278

open NumberField Height

private lemma w322697 {K : Type*} [Field K] [NumberField K]
    (F : InfinitePlace K → ℝ) :
    ∏ w : InfinitePlace K, F w ^ w.mult = ∏ φ : K →+* ℂ, F (InfinitePlace.mk φ) := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ => F (InfinitePlace.mk φ))]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => F w)
      (fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2]),
    Finset.prod_const, InfinitePlace.card_filter_mk_eq]

open scoped Classical in
private lemma w264716 {L L₁ : Type*} [Field L] [NumberField L] [Field L₁]
    [NumberField L₁] [Algebra L L₁] (φ : L →+* ℂ) :
    (Finset.univ.filter fun ψ : L₁ →+* ℂ => ψ.comp (algebraMap L L₁) = φ).card =
      Module.finrank L L₁ := by
  let : Algebra L ℂ := φ.toAlgebra
  rw [← AlgHom.card L L₁ ℂ, ← Finset.card_univ]
  refine (Finset.card_nbij (fun σ : L₁ →ₐ[L] ℂ => (σ : L₁ →+* ℂ)) (fun σ _ => ?_)
    AlgHom.coe_ringHom_injective.injOn (fun ψ hψ => ?_)).symm
  · simp [RingHom.algebraMap_toAlgebra]
  · have hψ' : ψ.comp (algebraMap L L₁) = φ := (Finset.mem_filter.mp hψ).2
    refine ⟨{ toRingHom := ψ, commutes' := fun r => ?_ }, Finset.mem_coe.mpr
      (Finset.mem_univ _), rfl⟩
    rw [RingHom.algebraMap_toAlgebra, ← hψ']
    rfl

private lemma w450420 {L L₁ : Type*} [Field L] [NumberField L] [Field L₁]
    [NumberField L₁] [Algebra L L₁] (G : (L →+* ℂ) → ℝ) :
    ∏ ψ : L₁ →+* ℂ, G (ψ.comp (algebraMap L L₁)) =
      (∏ φ : L →+* ℂ, G φ) ^ Module.finrank L L₁ := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ (fun ψ : L₁ →+* ℂ => ψ.comp (algebraMap L L₁))
    (fun ψ => G (ψ.comp (algebraMap L L₁))), ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun φ _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => G φ)
      (fun ψ hψ => by rw [(Finset.mem_filter.mp hψ).2]),
    Finset.prod_const]
  congr 1
  convert w264716 (L₁ := L₁) φ

private lemma w666586 {L L₁ : Type*} [Field L] [NumberField L] [Field L₁]
    [NumberField L₁] [Algebra L L₁] {ι : Type*} (y : ι → L) :
    ∏ w : InfinitePlace L₁, (⨆ i, w (algebraMap L L₁ (y i))) ^ w.mult =
      (∏ v : InfinitePlace L, (⨆ i, v (y i)) ^ v.mult) ^ Module.finrank L L₁ := by
  rw [w322697 (fun w => ⨆ i, w (algebraMap L L₁ (y i))),
    w322697 (fun v => ⨆ i, v (y i))]
  simp only [InfinitePlace.apply]
  exact w450420 (fun φ => ⨆ i, ‖φ (y i)‖)

private lemma w837832 {L L₁ : Type*} [Field L] [NumberField L] [Field L₁]
    [NumberField L₁] [Algebra L L₁] :
    Module.finrank (𝓞 L) (𝓞 L₁) = Module.finrank L L₁ := by
  have h₁ := Module.finrank_mul_finrank' (R := ℤ) (S := 𝓞 L) (𝓞 L₁)
  have h₂ := Module.finrank_mul_finrank ℚ L L₁
  rw [RingOfIntegers.rank, RingOfIntegers.rank, ← h₂] at h₁
  exact (Nat.eq_of_mul_eq_mul_left Module.finrank_pos h₁)

private lemma w395259 {L L₁ : Type*} [Field L] [NumberField L] [Field L₁]
    [NumberField L₁] [Algebra L L₁] {ι : Type*} [Finite ι] {x : ι → 𝓞 L} (hx : x ≠ 0) :
    ∏ᶠ w : FinitePlace L₁, ⨆ i, w (algebraMap L L₁ (x i)) =
      (∏ᶠ v : FinitePlace L, ⨆ i, v (x i)) ^ Module.finrank L L₁ := by
  set x₁ : ι → 𝓞 L₁ := fun i => algebraMap (𝓞 L) (𝓞 L₁) (x i)
  have w507341 : x₁ ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact Function.ne_iff.mpr ⟨i, fun h => hi
      (RingOfIntegers.algebraMap.injective L L₁ (by simpa [x₁] using h))⟩
  have h₀ := absNorm_mul_finprod_finitePlace_eq_one hx
  have h₁ := absNorm_mul_finprod_finitePlace_eq_one w507341
  have w477261 : Ideal.span (Set.range x₁) =
      (Ideal.span (Set.range x)).map (algebraMap (𝓞 L) (𝓞 L₁)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  rw [w477261, Ideal.absNorm_algebraMap, w837832] at h₁
  have hcoe : ∀ i, ((x₁ i : 𝓞 L₁) : L₁) = algebraMap L L₁ (x i) := fun i => rfl
  simp only [hcoe] at h₁
  push_cast at h₁
  rw [eq_inv_of_mul_eq_one_right h₁, eq_inv_of_mul_eq_one_right h₀, inv_pow]

private lemma w862029 {L L₁ : Type*} [Field L] [NumberField L] [Field L₁]
    [NumberField L₁] [Algebra L L₁] {ι : Type*} [Finite ι] (x : ι → 𝓞 L) :
    mulHeight (fun i => algebraMap L L₁ (x i)) =
      mulHeight (fun i => (x i : L)) ^ Module.finrank L L₁ := by
  by_cases hx : x = 0
  · subst hx
    simp
  have hxL : (fun i => (x i : L)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact Function.ne_iff.mpr ⟨i, by simpa using hi⟩
  have w981337 : (fun i => algebraMap L L₁ (x i)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hxL
    exact Function.ne_iff.mpr ⟨i, by simpa using hi⟩
  rw [NumberField.mulHeight_eq hxL, NumberField.mulHeight_eq w981337, mul_pow,
    w666586 (fun i => (x i : L)), w395259 hx]

private lemma w318237 {L L₁ : Type*} [Field L] [NumberField L] [Field L₁]
    [NumberField L₁] [Algebra L L₁] {ι : Type*} [Finite ι] (y : ι → L) :
    mulHeight (algebraMap L L₁ ∘ y) = mulHeight y ^ Module.finrank L L₁ := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  set n : ℕ := ∏ i, Algebra.natDenominator (y i)
  have halg : ∀ i, IsAlgebraic ℤ (y i) := fun i =>
    IsFractionRing.isAlgebraic_iff ℤ ℚ L |>.mpr (.of_finite ℚ (y i))
  have w143865 : n ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => (halg i).natDenominator_ne_zero
  have hint : ∀ i, IsIntegral ℤ ((n : L) * y i) := fun i => by
    rw [← nsmul_eq_mul, ← Algebra.natDenominator_dvd_iff]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  set x : ι → 𝓞 L := fun i => ⟨(n : L) * y i, hint i⟩
  have hc : (n : L) ≠ 0 := Nat.cast_ne_zero.mpr w143865
  have hc₁ : (n : L₁) ≠ 0 := Nat.cast_ne_zero.mpr w143865
  have hy : (fun i => (x i : L)) = (n : L) • y := rfl
  have hy₁ : (fun i => algebraMap L L₁ (x i)) = (n : L₁) • (algebraMap L L₁ ∘ y) := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    rw [show ((x i : 𝓞 L) : L) = n * y i from rfl, map_mul, map_natCast]
  have key := w862029 (L₁ := L₁) x
  rwa [hy, hy₁, mulHeight_smul_eq_mulHeight _ hc, mulHeight_smul_eq_mulHeight _ hc₁] at key

theorem w560834 : w592138 := by
  intro L L₁ _ _ _ _ _ ι _ y
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, w318237,
    Real.log_pow]

end w439130.w611278
