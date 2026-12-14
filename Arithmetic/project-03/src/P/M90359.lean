module
public import P.M82203
public import P.M69543
public import P.M15725
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.DedekindDomain.Dvr

@[expose] public section

noncomputable section

namespace w439130.w611278.Dual.w897831.w571840

open NumberField IsDedekindDomain IsLocalRing
open scoped NNReal

private theorem w152809 {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    (Q : Ideal R) [Algebra.FormallySmooth R B] :
    Algebra.FormallySmooth (R ⧸ Q) (B ⧸ Q.map (algebraMap R B)) := by
  refine Algebra.FormallySmooth.iff_comp_surjective.2 fun C _ _ J w513829 g => ?_
  letI : Algebra R C := ((algebraMap (R ⧸ Q) C).comp (Ideal.Quotient.mk Q)).toAlgebra
  haveI : IsScalarTower R (R ⧸ Q) C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let g' : B →ₐ[R] C ⧸ J :=
    (g.restrictScalars R).comp (Ideal.Quotient.mkₐ R (Q.map (algebraMap R B)))
  obtain ⟨f, hf⟩ := Algebra.FormallySmooth.comp_surjective R B J w513829 g'
  have w441061 : ∀ b ∈ Q.map (algebraMap R B), f b = 0 := by
    intro b hb
    refine Submodule.span_induction (hx := hb) ?_ (by simp) (fun x y _ _ hx hy => by
      rw [map_add, hx, hy, add_zero]) (fun a x _ hx => by rw [smul_eq_mul, map_mul, hx, mul_zero])
    rintro _ ⟨q, hq, rfl⟩
    rw [f.commutes]
    change algebraMap (R ⧸ Q) C (Ideal.Quotient.mk Q q) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hq, map_zero]
  let w862435 : B ⧸ Q.map (algebraMap R B) →ₐ[R ⧸ Q] C :=
    { Ideal.Quotient.lift _ f.toRingHom w441061 with
      commutes' := fun r => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
        change f (algebraMap R B r) = _
        rw [f.commutes]
        rfl }
  refine ⟨w862435, AlgHom.ext fun x => ?_⟩
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact AlgHom.congr_fun hf b

set_option maxHeartbeats 1000000 in
theorem w174183 {R F : Type} [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F]
    (A : Subalgebra R F) (Q : Ideal R) (hinj : Function.Injective (algebraMap R F)) (hQ : Q.IsMaximal)
    (w307765 : Q ≠ ⊥) (hfin : Finite (R ⧸ Q)) [Algebra.FormallySmooth R A] [Algebra.EssFiniteType R A]
    (P : Ideal A) [hPp : P.IsPrime] (hQP : Q.map (algebraMap R A) ≤ P)
    (w159613 : ∀ P' : Ideal A, P'.IsPrime → Q.map (algebraMap R A) ≤ P' → P' ≤ P → P ≤ P') :
    ∃ r : R, algebraMap R A r ∈ P ∧ algebraMap R A r ≠ 0 ∧
      ∀ a : A, a ≠ 0 → ∃ (n : ℕ) (s t : A), s ∉ P ∧ t ∉ P ∧ a * s = algebraMap R A r ^ n * t := by
  classical
  haveI : IsNoetherianRing A := Algebra.EssFiniteType.isNoetherianRing R A
  have hcomap : P.comap (algebraMap R A) = Q :=
    (hQ.eq_of_le (Ideal.IsPrime.comap (algebraMap R A)).ne_top
      (Ideal.map_le_iff_le_comap.1 hQP)).symm
  let B := Localization.AtPrime P
  haveI : IsNoetherianRing B := IsLocalization.isNoetherianRing P.primeCompl B inferInstance
  haveI : IsDomain B := IsLocalization.isDomain_localization P.primeCompl_le_nonZeroDivisors
  haveI : Algebra.FormallySmooth A B := Algebra.FormallySmooth.of_isLocalization P.primeCompl
  haveI : Algebra.FormallySmooth R B := Algebra.FormallySmooth.comp R A B
  haveI : Algebra.EssFiniteType A B := Algebra.EssFiniteType.of_isLocalization _ P.primeCompl
  haveI : Algebra.EssFiniteType R B := Algebra.EssFiniteType.comp R A B
  set I := Q.map (algebraMap R B) with hI
  have w167078 : I = (Q.map (algebraMap R A)).map (algebraMap A B) := by
    rw [hI, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  have hIm : I ≤ maximalIdeal B := by
    rw [w167078, ← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.map_mono hQP
  haveI : Nontrivial (B ⧸ I) := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top
    (maximalIdeal.isMaximal B).ne_top hIm)
  haveI : IsLocalRing (B ⧸ I) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  letI : Field (R ⧸ Q) := Ideal.Quotient.field Q
  haveI : Finite (R ⧸ Q) := hfin
  letI : Algebra (R ⧸ Q) (B ⧸ I) := Ideal.Quotient.algebraQuotientMapQuotient
  have w596599 : Algebra.FormallySmooth (R ⧸ Q) (B ⧸ I) := w152809 Q
  have w162504 : Algebra.EssFiniteType (R ⧸ Q) (B ⧸ I) :=
    (inferInstance : Algebra.EssFiniteType (R ⧸ Q) (B ⧸ Q.map (algebraMap R B)))
  have hprime : ∀ p : Ideal (B ⧸ I), p.IsPrime → p.IsMaximal := by
    intro p hp
    let J := p.comap (Ideal.Quotient.mk I)
    have w817069 : J.comap (algebraMap A B) = P := by
      refine le_antisymm ?_ (w159613 _ (Ideal.IsPrime.comap _) ?_ ?_)
      · exact (Ideal.comap_mono (le_maximalIdeal (Ideal.IsPrime.comap _).ne_top)).trans
          (Localization.AtPrime.under_maximalIdeal (I := P)).le
      · rw [Ideal.map_le_iff_le_comap, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
        intro q hq
        change Ideal.Quotient.mk I (algebraMap R B q) ∈ p
        rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hq)]
        exact p.zero_mem
      · exact (Ideal.comap_mono (le_maximalIdeal (Ideal.IsPrime.comap _).ne_top)).trans
          (Localization.AtPrime.under_maximalIdeal (I := P)).le
    have w513829 : J = maximalIdeal B := by
      rw [← IsLocalization.map_comap P.primeCompl B J]
      change Ideal.map (algebraMap A B) (J.comap (algebraMap A B)) = _
      rw [w817069, Localization.AtPrime.map_eq_maximalIdeal]
    have w527694 : p = maximalIdeal (B ⧸ I) := by
      refine le_antisymm (le_maximalIdeal hp.ne_top) fun x hx => ?_
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hb : b ∈ maximalIdeal B := by
        by_contra h
        exact hx ((notMem_maximalIdeal.1 h).map _)
      rw [← w513829] at hb
      exact hb
    rw [w527694]
    exact maximalIdeal.isMaximal _
  haveI : Ring.KrullDimLE 0 (B ⧸ I) := Ring.krullDimLE_zero_iff.2 hprime
  haveI : IsArtinianRing (B ⧸ I) := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  have w291879 : IsField (B ⧸ I) := w681870.w398652.w435770 (R ⧸ Q) (B ⧸ I) w162504 w596599
  have w651298 : I.IsMaximal := Ideal.Quotient.maximal_of_isField I w291879
  have w379589 : I = maximalIdeal B := IsLocalRing.eq_maximalIdeal w651298
  haveI : Q.IsPrime := hQ.isPrime
  let w275361 := Localization.AtPrime Q
  haveI : IsDiscreteValuationRing w275361 :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R w307765 w275361
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible w275361
  have hunit : ∀ y : Q.primeCompl, IsUnit (algebraMap R B y) := by
    rintro ⟨y, hy⟩
    change IsUnit (algebraMap R B y)
    rw [IsScalarTower.algebraMap_apply R A B]
    exact IsLocalization.map_units B (⟨algebraMap R A y, fun h => hy (by rw [← hcomap]; exact h)⟩ :
      P.primeCompl)
  let φ : w275361 →+* B := IsLocalization.lift hunit
  have hφ : φ.comp (algebraMap R w275361) = algebraMap R B := IsLocalization.lift_comp hunit
  have w637200 : maximalIdeal B = Ideal.span {φ ϖ} := by
    rw [← w379589, hI, ← hφ, ← Ideal.map_map, Localization.AtPrime.map_eq_maximalIdeal,
      (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ, Ideal.map_span,
      Set.image_singleton]
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.mk'_surjective Q.primeCompl ϖ
  change IsLocalization.mk' w275361 r s = ϖ at hrs
  have w905690 : IsUnit (φ (algebraMap R w275361 s)) := by
    rw [← RingHom.comp_apply, hφ]
    exact hunit s
  have hmax : maximalIdeal B = Ideal.span {algebraMap A B (algebraMap R A r)} := by
    rw [w637200, ← Ideal.span_singleton_mul_right_unit w905690, ← map_mul, ← hrs, IsLocalization.mk'_spec,
      ← RingHom.comp_apply, hφ, IsScalarTower.algebraMap_apply R A B]
  have w713276 : maximalIdeal B ≠ ⊥ := by
    rw [← w379589]
    obtain ⟨q, hq, w190203⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w307765
    intro hbot
    have hmem : algebraMap R B q ∈ I := Ideal.mem_map_of_mem _ hq
    rw [hbot, Ideal.mem_bot, IsScalarTower.algebraMap_apply R A B] at hmem
    have w671926 : algebraMap R A q = 0 :=
      IsLocalization.injective (M := P.primeCompl) (S := B) P.primeCompl_le_nonZeroDivisors
        (by rw [hmem, map_zero])
    have hF0 : algebraMap R F q = 0 := congrArg Subtype.val w671926
    exact w190203 (hinj (hF0.trans (map_zero _).symm))
  haveI : IsPrincipalIdealRing B :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (R := B)).out 5 1).1
      (show (maximalIdeal B).IsPrincipal from ⟨⟨_, hmax⟩⟩)
  haveI : IsDiscreteValuationRing B := ⟨w713276⟩
  have hirr : Irreducible (algebraMap A B (algebraMap R A r)) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).2 hmax
  have w366788 : Function.Injective (algebraMap A B) :=
    IsLocalization.injective (M := P.primeCompl) (S := B) P.primeCompl_le_nonZeroDivisors
  refine ⟨r, ?_, fun h => hirr.ne_zero (by rw [h, map_zero]), fun a ha => ?_⟩
  · exact (IsLocalization.AtPrime.to_map_mem_maximal_iff B P (algebraMap R A r)).1
      (by rw [hmax]; exact Ideal.mem_span_singleton_self _)
  have hb : algebraMap A B a ≠ 0 := fun h => ha (w366788 (by rw [h, map_zero]))
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb hirr
  obtain ⟨⟨t, s⟩, w082701⟩ := IsLocalization.surj P.primeCompl (u : B)
  have ht : t ∉ P := by
    have hu' : IsUnit (algebraMap A B t) := by
      rw [← w082701]
      exact u.isUnit.mul (IsLocalization.map_units B s)
    exact (IsLocalization.AtPrime.isUnit_to_map_iff B P t).1 hu'
  refine ⟨n, s, t, s.2, ht, w366788 ?_⟩
  rw [map_mul, map_mul, map_pow, hu, ← w082701]
  ring

public theorem w418113 : w571840 := by
  intro L K L' K' _ _ _ _ _ _ _ _ _ _ w w' O v w387345 w970075 hcomp w448920 hO hL
  obtain ⟨w596599, hef, -⟩ := w681870.w398652.w174969 L K L' K' w w' O w387345.2.2 w387345.2.1 w970075 hcomp w448920
  haveI := w596599
  haveI := hef
  have hA1 : ∀ a ∈ Algebra.adjoin (𝓞 L') (algebraMap K K' '' O), v a ≤ 1 :=
    fun a ha => w870144 hO hL ha
  obtain ⟨P, hPp, hP⟩ := w115462 _ hA1
  have hwP : w'.asIdeal.map (algebraMap (𝓞 L') (Algebra.adjoin (𝓞 L') (algebraMap K K' '' O))) ≤ P := by
    rw [Ideal.map_le_iff_le_comap]
    intro c hc
    exact (hP _).2 (w579009 hL ((w'.valuation_lt_one_iff_mem (K := L') c).2 hc))
  haveI : Finite (𝓞 L' ⧸ w'.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot w'.asIdeal w'.ne_bot
  obtain ⟨r, w518737, hr0, hfac⟩ := w174183 (Algebra.adjoin (𝓞 L') (algebraMap K K' '' O)) w'.asIdeal
    ((algebraMap L' K').injective.comp (IsFractionRing.injective (𝓞 L') L')) w'.isMaximal w'.ne_bot
    inferInstance P hwP (fun P' hP' hw hle => w161501 (hP' := hP') w970075 hcomp.1 w448920 hO P hP P' hw hle)
  have hv1 : ∀ a : Algebra.adjoin (𝓞 L') (algebraMap K K' '' O), a ∉ P → v (a : K') = 1 :=
    fun a ha => le_antisymm (hA1 _ a.2) (not_lt.1 fun h => ha ((hP a).2 h))
  have w012822 : v (algebraMap (𝓞 L') K' r) < 1 := (hP _).1 w518737
  have w221876 : algebraMap (𝓞 L') K' r ≠ 0 := fun h => hr0 (Subtype.ext h)
  have w273681 : v (algebraMap (𝓞 L') K' r) ≠ 0 := (Valuation.ne_zero_iff v).2 w221876
  have w080488 : ∀ y ∈ Algebra.adjoin (𝓞 L') (algebraMap K K' '' O), y ≠ 0 → ∃ (n : ℕ) (s t : K'),
      s ∈ Algebra.adjoin (𝓞 L') (algebraMap K K' '' O) ∧ t ∈ Algebra.adjoin (𝓞 L') (algebraMap K K' '' O) ∧
      v s = 1 ∧ v t = 1 ∧ y * s = algebraMap (𝓞 L') K' r ^ n * t ∧ v y = v (algebraMap (𝓞 L') K' r) ^ n := by
    intro y hy hy0
    obtain ⟨n, s, t, hs, ht, e⟩ := hfac ⟨y, hy⟩ (fun h => hy0 (congrArg Subtype.val h))
    have e' : y * s = algebraMap (𝓞 L') K' r ^ n * t := congrArg Subtype.val e
    refine ⟨n, s, t, s.2, t.2, hv1 s hs, hv1 t ht, e', ?_⟩
    have w573381 := congrArg v e'
    rwa [map_mul, map_mul, map_pow, hv1 s hs, hv1 t ht, mul_one, mul_one] at w573381
  refine ⟨r, w012822, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨y, hy, t, ht, w846707, hxt⟩ := w601936 w387345.1 hcomp.2.2 x
    have hy0 : y ≠ 0 := by rw [← hxt]; exact mul_ne_zero hx w846707
    obtain ⟨n, -, -, -, -, -, -, -, hvy⟩ := w080488 y hy hy0
    obtain ⟨m, -, -, -, -, -, -, -, hvt⟩ := w080488 t ht w846707
    have w531241 : v t ≠ 0 := (Valuation.ne_zero_iff v).2 w846707
    refine ⟨(n : ℤ) - m, ?_⟩
    show v x = v (algebraMap (𝓞 L') K' r) ^ ((n : ℤ) - m)
    rw [zpow_sub₀ w273681, zpow_natCast, zpow_natCast, ← hvy, ← hvt, ← hxt, map_mul,
      mul_div_cancel_right₀ _ w531241]
  · obtain ⟨y, hy, t, ht, w846707, hxt⟩ := w601936 w387345.1 hcomp.2.2 x
    by_cases hx0 : x = 0
    · exact ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, map_one v, by rw [hx0, zero_mul]⟩
    have hy0 : y ≠ 0 := by rw [← hxt]; exact mul_ne_zero hx0 w846707
    obtain ⟨n, s₁, t₁, hs₁, ht₁, w410421, w401132, e₁, hvy⟩ := w080488 y hy hy0
    obtain ⟨m, s₂, t₂, hs₂, ht₂, w088879, w837483, e₂, hvt⟩ := w080488 t ht w846707
    have hmn : m ≤ n := by
      have h : v y ≤ v t := by
        rw [← hxt, map_mul]
        exact mul_le_of_le_one_left' hx
      rw [hvy, hvt] at h
      exact (pow_le_pow_iff_right_of_lt_one₀ (pos_iff_ne_zero.2 w273681) w012822).1 h
    refine ⟨algebraMap (𝓞 L') K' r ^ (n - m) * (t₁ * s₂),
      Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Subalgebra.algebraMap_mem _ r) _)
        (Subalgebra.mul_mem _ ht₁ hs₂),
      s₁ * t₂, Subalgebra.mul_mem _ hs₁ ht₂, by rw [map_mul, w410421, w837483, mul_one], ?_⟩
    refine mul_left_cancel₀ (pow_ne_zero m w221876) ?_
    calc algebraMap (𝓞 L') K' r ^ m * (x * (s₁ * t₂))
        = x * s₁ * (algebraMap (𝓞 L') K' r ^ m * t₂) := by ring
      _ = x * t * s₁ * s₂ := by rw [← e₂]; ring
      _ = algebraMap (𝓞 L') K' r ^ n * t₁ * s₂ := by rw [hxt, e₁]
      _ = algebraMap (𝓞 L') K' r ^ m * (algebraMap (𝓞 L') K' r ^ (n - m) * (t₁ * s₂)) := by
        rw [show algebraMap (𝓞 L') K' r ^ n = algebraMap (𝓞 L') K' r ^ m * algebraMap (𝓞 L') K' r ^ (n - m) by
          rw [← pow_add, Nat.add_sub_cancel' hmn]]
        ring

end w439130.w611278.Dual.w897831.w571840
