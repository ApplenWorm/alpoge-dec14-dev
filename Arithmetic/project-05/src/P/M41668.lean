module
public import Mathlib

@[expose] public section

noncomputable section
namespace w439130.w056610.w325143
open NumberField

variable {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]

private lemma w322697 {K : Type} [Field K] [NumberField K] {M : Type}
    [CommMonoid M] (f : InfinitePlace K → M) :
    ∏ v : InfinitePlace K, f v ^ v.mult = ∏ φ : K →+* ℂ, f (InfinitePlace.mk φ) := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ (fun φ => InfinitePlace.mk φ)
    (fun φ => f (InfinitePlace.mk φ))]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_congr rfl (fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2]), Finset.prod_const,
    InfinitePlace.card_filter_mk_eq]

private lemma w800062 {M : Type} [CommMonoid M] (g : (k →+* ℂ) → M) :
    ∏ ψ : F →+* ℂ, g (ψ.comp (algebraMap k F)) = (∏ φ : k →+* ℂ, g φ) ^ Module.finrank k F := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ (fun ψ : F →+* ℂ => ψ.comp (algebraMap k F)),
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun φ _ => ?_
  rw [Finset.prod_congr rfl (fun ψ hψ => by rw [(Finset.mem_filter.mp hψ).2]), Finset.prod_const]
  congr 1
  let : Algebra k ℂ := φ.toAlgebra
  rw [← AlgHom.card k F ℂ, ← Finset.card_univ]
  refine (Finset.card_nbij AlgHom.toRingHom (fun σ _ => ?_) AlgHom.coe_ringHom_injective.injOn
    (fun ψ hψ => ?_)).symm
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    ext c
    simp [RingHom.algebraMap_toAlgebra]
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hψ
    exact ⟨⟨ψ, fun c => by simp [RingHom.algebraMap_toAlgebra, ← hψ]⟩, by simp, rfl⟩

private lemma w395394 {M : Type} [CommMonoid M] (f : InfinitePlace k → M) :
    ∏ w : InfinitePlace F, f (w.comap (algebraMap k F)) ^ w.mult =
      (∏ v : InfinitePlace k, f v ^ v.mult) ^ Module.finrank k F := by
  rw [w322697 (fun w : InfinitePlace F => f (w.comap (algebraMap k F))),
    w322697 f]
  simp_rw [InfinitePlace.comap_mk]
  exact w800062 (fun φ => f (InfinitePlace.mk φ))

private lemma w881135 {K : Type} [Field K] [NumberField K] {ι : Type} [Finite ι]
    (z : ι → 𝓞 K) (hz : (fun i => (z i : K)) ≠ 0) :
    Height.mulHeight (fun i => (z i : K)) * (Ideal.span (Set.range z)).absNorm =
      ∏ v : InfinitePlace K, (⨆ i, v (z i)) ^ v.mult := by
  have hz' : z ≠ 0 := fun h => hz (by ext i; simp [h])
  rw [NumberField.mulHeight_eq hz, mul_assoc, mul_comm (∏ᶠ v : FinitePlace K, _),
    absNorm_mul_finprod_finitePlace_eq_one hz', mul_one]

private lemma w659254 {ι : Type} [Finite ι] (x : ι → k) :
    Height.mulHeight (fun i => algebraMap k F (x i)) = Height.mulHeight x ^ Module.finrank k F := by
  rcases eq_or_ne x 0 with rfl | hx
  · have h0 : (fun i : ι => algebraMap k F ((0 : ι → k) i)) = 0 := by ext; simp
    rw [h0, Height.mulHeight_zero, Height.mulHeight_zero, one_pow]
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 k)) x
  choose y hy using hb
  set y' : ι → 𝓞 F := fun i => algebraMap (𝓞 k) (𝓞 F) (y i) with hy'
  have hcoe : ∀ i, ((y' i : 𝓞 F) : F) = algebraMap k F (y i : k) := fun _ => rfl
  have w051119 : ((b : 𝓞 k) : k) ≠ 0 := by
    exact_mod_cast nonZeroDivisors.coe_ne_zero b
  have hbF : algebraMap k F ((b : 𝓞 k) : k) ≠ 0 := (map_ne_zero _).mpr w051119
  have hyk : (fun i => (y i : k)) = ((b : 𝓞 k) : k) • x := by
    ext i
    rw [Pi.smul_apply, smul_eq_mul, ← Algebra.smul_def' (A := k) ((b : 𝓞 k)) (x i)]
    exact hy i
  have w726112 : (fun i => ((y' i : 𝓞 F) : F)) =
      algebraMap k F ((b : 𝓞 k) : k) • (fun i => algebraMap k F (x i)) := by
    ext i
    rw [hcoe, congrFun hyk i]
    simp
  have hk : Height.mulHeight x = Height.mulHeight (fun i => (y i : k)) := by
    rw [hyk, Height.mulHeight_smul_eq_mulHeight _ w051119]
  have hF : Height.mulHeight (fun i => algebraMap k F (x i)) =
      Height.mulHeight (fun i => (y' i : F)) := by
    rw [w726112, Height.mulHeight_smul_eq_mulHeight _ hbF]
  have w738429 : (fun i => (y i : k)) ≠ 0 := by
    rw [hyk]
    exact smul_ne_zero w051119 hx
  have w505548 : (fun i => (y' i : F)) ≠ 0 := by
    rw [w726112]
    refine smul_ne_zero hbF fun h => hx ?_
    ext i
    simpa using congrFun h i
  have w477261 : Ideal.span (Set.range y') =
      (Ideal.span (Set.range y)).map (algebraMap (𝓞 k) (𝓞 F)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  have hnorm : (Ideal.span (Set.range y')).absNorm =
      (Ideal.span (Set.range y)).absNorm ^ Module.finrank k F := by
    rw [w477261, Ideal.absNorm_algebraMap, IsFractionRing.finrank_eq (𝓞 k) k (𝓞 F) F]
  have w728137 : ∏ w : InfinitePlace F, (⨆ i, w (y' i)) ^ w.mult =
      (∏ v : InfinitePlace k, (⨆ i, v (y i)) ^ v.mult) ^ Module.finrank k F := by
    rw [← w395394 (fun v : InfinitePlace k => ⨆ i, v (y i))]
    simp_rw [hcoe, InfinitePlace.comap_apply]
  have w568829 := w881135 y w738429
  have w772004 := w881135 y' w505548
  have hN : ((Ideal.span (Set.range y)).absNorm : ℝ) ≠ 0 := by
    rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_eq_bot]
    intro h
    apply w738429
    ext i
    simp [h (y i) (Set.mem_range_self i)]
  rw [hF, hk]
  rw [w728137, ← w568829, hnorm, Nat.cast_pow, mul_pow] at w772004
  exact mul_right_cancel₀ (pow_ne_zero _ hN) w772004

theorem w469177 {ι : Type} [Finite ι] (x : ι → k) :
    Height.logHeight (fun i => algebraMap k F (x i)) = Module.finrank k F * Height.logHeight x := by
  rw [Height.logHeight_eq_log_mulHeight, Height.logHeight_eq_log_mulHeight, w659254,
    Real.log_pow]

end w439130.w056610.w325143
