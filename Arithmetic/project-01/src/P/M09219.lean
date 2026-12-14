import Mathlib

set_option autoImplicit false
open Polynomial IsDedekindDomain
namespace w341306.w600612

theorem v807956 {B M : Type} [CommRing B] [IsDedekindDomain B] [Field M] [Algebra B M] [IsFractionRing B M] (P : Ideal B)
    (hP : P.IsPrime) (h0 : P ≠ ⊥) : ∃ O : ValuationSubring M, (∀ (y : M) (d n : B), d ∉ P →
      y * algebraMap B M d = algebraMap B M n → y ∈ O ∧ (n ∈ P → O.valuation y < 1)) ∧
      ∀ y ∈ O, ∃ d n : B, d ∉ P ∧ y * algebraMap B M d = algebraMap B M n := by
  let v : HeightOneSpectrum B := ⟨P, hP, h0⟩
  refine ⟨(v.valuation M).valuationSubring, fun y d n hd e => ?_, fun y hy => ?_⟩
  · have h : v.valuation M y = v.valuation M (algebraMap B M n) := by
      rw [← e, map_mul, (v.valuation_eq_one_iff_notMem (K := M)).2 hd, mul_one]
    refine ⟨h.le.trans (v.valuation_le_one n), fun hn => ?_⟩
    rw [← (v.valuation M).isEquiv_valuation_valuationSubring.lt_one_iff_lt_one, h]
    exact (v.valuation_lt_one_iff_mem n).2 hn
  · obtain ⟨n, d, e⟩ := v.exists_primeCompl_mul_eq_of_integer y hy
    exact ⟨d, n, d.2, e⟩

theorem v738330 (k M : Type) [Field k] [Algebra k ℂ] [Field M] [Algebra k M] [Algebra (RatFunc k) M] [Algebra k[X] M]
    [IsScalarTower k[X] (RatFunc k) M] [IsScalarTower k k[X] M] [FiniteDimensional (RatFunc k) M] [IsGalois (RatFunc k) M] :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra k B) (ρ : (M ≃ₐ[RatFunc k] M) →* B ≃ₐ[k] B) (x : B),
      Transcendental k x ∧ (∀ b, (∀ g, ρ g b = b) ↔ b ∈ Algebra.adjoin k {x}) ∧
      (∀ (φ : B →ₐ[k] ℂ) g, (∀ b, φ (ρ g b) = φ b) → g = 1 ∨ ∃ O : ValuationSubring M,
        (∀ t : RatFunc k, aeval (φ x) t.denom ≠ 0 → algebraMap _ M t ∈ O) ∧ ∀ y ∈ O, O.valuation (g y - y) < 1) ∧
      ∀ y : M, ∃ (b : B) (q : RatFunc k) (μ : k[X][X]), q ≠ 0 ∧ μ.Monic ∧
        minpoly (RatFunc k) (q • y) = μ.map (algebraMap k[X] (RatFunc k)) ∧ (∀ g, g y = y → ρ g b = b) ∧
          ∀ φ : B →ₐ[k] ℂ, μ.eval₂ (aeval (φ x) : k[X] →ₐ[k] ℂ).toRingHom (φ b) = 0 := by
  let B := integralClosure k[X] M
  let ρ : (M ≃ₐ[RatFunc k] M) →* B ≃ₐ[k] B :=
    (AlgEquiv.restrictScalarsHom k).comp (galRestrict k[X] (RatFunc k) M B).toMonoidHom
  have hρ : ∀ g (b : B), algebraMap B M (ρ g b) = g (algebraMap B M b) := fun g b => algebraMap_galRestrict_apply k[X] g b
  have inj : Function.Injective (algebraMap B M) := Subtype.val_injective
  have w731930 : ∀ p : k[X], algebraMap B M (algebraMap k[X] B p) = algebraMap (RatFunc k) M (algebraMap k[X] (RatFunc k) p) :=
    fun p => IsScalarTower.algebraMap_apply k[X] (RatFunc k) M p
  have inj' : Function.Injective (algebraMap k[X] B) := fun p q h => IsFractionRing.injective k[X] (RatFunc k)
    ((algebraMap (RatFunc k) M).injective (by rw [← w731930, ← w731930, h]))
  have ae : ∀ p : k[X], aeval (algebraMap k[X] B X) p = algebraMap k[X] B p := fun p => by
    rw [aeval_algebraMap_apply, aeval_X_left_apply]
  have w654989 : ∀ (φ : B →ₐ[k] ℂ) (p : k[X]), aeval (φ (algebraMap k[X] B X)) p = φ (algebraMap k[X] B p) := fun φ p => by
    rw [aeval_algHom_apply, ae]
  have : IsDedekindDomain B := integralClosure.isDedekindDomain k[X] (RatFunc k) M
  have : IsFractionRing B M := integralClosure.isFractionRing_of_finite_extension (RatFunc k) M
  refine ⟨B, inferInstance, inferInstance, ρ, algebraMap k[X] B X, (transcendental_algebraMap_iff inj').2 (transcendental_X k),
    fun b => ?_, fun φ g h => ?_, fun y => ?_⟩
  · rw [Algebra.adjoin_singleton_eq_range_aeval]
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨p, hp⟩ := (Algebra.isInvariant_of_isGalois' k[X] (RatFunc k) M B).1 b fun g => by
        obtain ⟨g, rfl⟩ := (galRestrict k[X] (RatFunc k) M B).surjective g
        exact h g
      exact ⟨p, (ae p).trans hp⟩
    · rintro ⟨p, rfl⟩ g
      refine inj ?_
      rw [hρ, show (aeval (algebraMap k[X] B X) : k[X] →ₐ[k] B).toRingHom p = _ from ae p, w731930, AlgEquiv.commutes]
  · by_cases h0 : RingHom.ker φ = ⊥
    · refine Or.inl ((galRestrict k[X] (RatFunc k) M B).injective (AlgEquiv.ext fun b => ?_))
      rw [map_one]
      exact (RingHom.injective_iff_ker_eq_bot φ).2 h0 (h b)
    obtain ⟨O, w802905, w538570⟩ := v807956 (M := M) (RingHom.ker φ) (RingHom.ker_isPrime φ) h0
    refine Or.inr ⟨O, fun t ht => (w802905 _ (algebraMap k[X] B t.denom) (algebraMap k[X] B t.num) (by rwa [w654989] at ht) ?_).1, fun y hy => ?_⟩
    · rw [w731930, w731930, ← map_mul]
      exact congrArg _ ((eq_div_iff (RatFunc.algebraMap_ne_zero t.denom_ne_zero)).1 t.num_div_denom.symm)
    · obtain ⟨d, n, hd, e⟩ := w538570 y hy
      have e' : g y * g (algebraMap B M d) = g (algebraMap B M n) := by rw [← map_mul, e]
      refine (w802905 _ (d * ρ g d) (ρ g n * d - n * ρ g d) ?_ ?_).2 ?_
      · rw [RingHom.mem_ker, map_mul, h]
        exact mul_ne_zero hd hd
      · rw [map_sub, map_mul, map_mul, map_mul, hρ, hρ, ← e', ← e]; ring
      · rw [RingHom.mem_ker, map_sub, map_mul, map_mul, h, h, sub_self]
  · obtain ⟨q, q0, hq⟩ := ((IsFractionRing.isAlgebraic_iff k[X] (RatFunc k) M).2
      (Algebra.IsAlgebraic.isAlgebraic y)).exists_integral_multiple
    have hb : IsIntegral k[X] (⟨q • y, hq⟩ : B) := integralClosure.isIntegral _
    have e : algebraMap B M ⟨q • y, hq⟩ = algebraMap k[X] (RatFunc k) q • y := (algebraMap_smul (RatFunc k) q y).symm
    refine ⟨⟨q • y, hq⟩, algebraMap k[X] (RatFunc k) q, minpoly k[X] (⟨q • y, hq⟩ : B), RatFunc.algebraMap_ne_zero q0,
      minpoly.monic hb, ?_, fun g hg => inj ?_, fun φ => ?_⟩
    · rw [← e]; exact minpoly.isIntegrallyClosed_eq_field_fractions (RatFunc k) M hb
    · rw [hρ, e, map_smul, hg]
    · have h1 : (aeval (φ (algebraMap k[X] B X)) : k[X] →ₐ[k] ℂ).toRingHom = φ.toRingHom.comp (algebraMap k[X] B) :=
        RingHom.ext (w654989 φ)
      rw [h1]
      refine (hom_eval₂ _ (algebraMap k[X] B) φ.toRingHom _).symm.trans ?_
      rw [← aeval_def, minpoly.aeval, map_zero]

attribute [local instance] Polynomial.algebra in
theorem w220534 (k Ω : Type) [Field k] [Algebra k ℂ] [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω]
    [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] (S : Set ℂ) (hS : S.Finite) (μ : k[X][X]) (hμ : μ.Monic) (p : ℂ[X])
    (h : ∀ t ∉ S, μ.eval₂ (aeval t : k[X] →ₐ[k] ℂ).toRingHom (p.eval t) = 0) (b : Ω)
    (hb : minpoly (RatFunc k) b = μ.map (algebraMap k[X] (RatFunc k))) :
    b ∈ IntermediateField.adjoin (RatFunc k) {c : Ω | IsAlgebraic k c} := by
  have h1 : μ.eval₂ (mapRingHom (algebraMap k ℂ)) p = 0 := by
    refine eq_zero_of_infinite_isRoot _ (hS.infinite_compl.mono fun t ht => ?_)
    refine (hom_eval₂ μ (mapRingHom (algebraMap k ℂ)) (evalRingHom t) p).trans (Eq.trans ?_ (h t ht))
    congr 1
    exact RingHom.ext fun q => eval_map_algebraMap q t
  have h2 : IsIntegral k[X] p := ⟨μ, hμ, h1⟩
  let E := algebraicClosure k ℂ
  obtain ⟨p', rfl⟩ : p ∈ lifts (algebraMap E ℂ) := (lifts_iff_coeff_lifts p).2 fun n =>
    ⟨⟨p.coeff n, mem_algebraicClosure_iff'.2 (h2.coeff n)⟩, rfl⟩
  have h3 : μ.eval₂ (mapRingHom (algebraMap k E)) p' = 0 := by
    refine map_injective (algebraMap E ℂ) (algebraMap E ℂ).injective ?_
    rw [Polynomial.map_zero, ← h1]
    refine (hom_eval₂ μ (mapRingHom (algebraMap k E)) (mapRingHom (algebraMap E ℂ)) p').trans ?_
    rw [mapRingHom_comp, ← IsScalarTower.algebraMap_eq]
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed (RatFunc k)
  let j : E →ₐ[k] Ω := IsAlgClosed.lift
  have h4 : aeval (p'.eval₂ j.toRingHom (algebraMap (RatFunc k) Ω RatFunc.X)) (minpoly (RatFunc k) b) = 0 := by
    have := congrArg (eval₂RingHom j.toRingHom (algebraMap (RatFunc k) Ω RatFunc.X)) h3
    rw [hom_eval₂, map_zero] at this
    rw [hb, aeval_def, eval₂_map, ← this]
    congr 1
    refine Polynomial.ringHom_ext (fun a => ?_) (by simp)
    simp [IsScalarTower.algebraMap_apply k (RatFunc k) Ω]
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root (Algebra.IsAlgebraic.isAlgebraic b) h4
  rw [← hσ, eval₂_eq_sum_range, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_mul, map_pow, AlgEquiv.commutes]
  refine mul_mem (IntermediateField.subset_adjoin _ _ ?_) (pow_mem (IntermediateField.algebraMap_mem _ _) _)
  exact ((Algebra.IsAlgebraic.isAlgebraic (p'.coeff i)).algHom j).algHom (σ.toAlgHom.restrictScalars k)

end w341306.w600612
