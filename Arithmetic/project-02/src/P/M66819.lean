import P.M82706

noncomputable section
namespace w439130.w893729.w052580
open NumberField

namespace w020843

set_option linter.unusedSectionVars false

variable {E : Type} [Field E] [NumberField E]

theorem v903242 (v : FinitePlace E) (a : E) : a ∈ v142819 v ↔ v a ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', NNReal.coe_le_one,
    WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)]
  rfl

theorem w286886 (v : FinitePlace E) : v142819 v ≠ ⊤ := by
  intro h
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.maximalIdeal.ne_bot
  have h1 : v (algebraMap (𝓞 E) E x) < 1 := by
    rw [← FinitePlace.norm_embedding_eq]
    exact (FinitePlace.norm_lt_one_iff_mem (K := E) (v := v.maximalIdeal) x).mpr hx
  have w713276 : algebraMap (𝓞 E) E x ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).mpr hx0
  have h2 : (algebraMap (𝓞 E) E x)⁻¹ ∈ v142819 v := by rw [h]; trivial
  rw [v903242, map_inv₀, inv_le_one₀ (FinitePlace.pos_iff.mpr w713276)] at h2
  exact absurd h1 (not_lt.mpr h2)

theorem w566179 (O : ValuationSubring E) (x : 𝓞 E) : (x : E) ∈ O := by
  have w573381 := Valuation.valuationSubring.integers (v := O.valuation)
  have hi : IsIntegral O.valuation.valuationSubring (x : E) :=
    (RingOfIntegers.isIntegral_coe x).tower_top
  exact O.mem_of_valuation_le_one _ (w573381.mem_of_integral hi)

theorem v400669 (O : ValuationSubring E) (y : O) (hy : y ∉ IsLocalRing.maximalIdeal O) :
    (y : E)⁻¹ ∈ O := by
  have hu : IsUnit y := by simpa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hy
  have h1 : O.valuation (y : E) = 1 := (O.valuation_eq_one_iff y).mp hu
  apply O.mem_of_valuation_le_one
  rw [map_inv₀, h1, inv_one]

theorem w692591 (O : ValuationSubring E) (hO : O ≠ ⊤) : ∃ v : FinitePlace E, v142819 v = O := by
  let f : 𝓞 E →+* O := (algebraMap (𝓞 E) E).codRestrict O (fun x => w566179 O x)
  let P' : Ideal (𝓞 E) := Ideal.comap f (IsLocalRing.maximalIdeal O)
  have hP' : P' ≠ ⊥ := by
    intro hbot
    apply hO
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 E) x
    have w055743 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have w872332 : f b ∉ IsLocalRing.maximalIdeal O := by
      intro hm
      have w523364 : b ∈ P' := hm
      rw [hbot] at w523364
      exact w055743 ((Submodule.mem_bot _).mp w523364)
    rw [div_eq_mul_inv]
    exact O.mul_mem _ _ (w566179 O a) (v400669 O (f b) w872332)
  let P : IsDedekindDomain.HeightOneSpectrum (𝓞 E) := ⟨P', inferInstance, hP'⟩
  refine ⟨FinitePlace.mk P, ?_⟩
  have hball : v142819 (FinitePlace.mk P) = (P.valuation E).valuationSubring := by
    simp only [v142819, FinitePlace.maximalIdeal_mk]
  rw [hball, ← IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
  refine ValuationSubring.eq_of_le_of_ne_top _ ?_ hO
  intro y hy
  rw [IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring] at hy
  obtain ⟨n, d, hnd⟩ :=
    IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer P y hy
  have hd : f d ∉ IsLocalRing.maximalIdeal O := d.2
  have w579870 : (d : 𝓞 E) ≠ 0 := fun h => d.2 (h ▸ P.asIdeal.zero_mem)
  have w713276 : algebraMap (𝓞 E) E d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).mpr w579870
  have hy' : y = algebraMap (𝓞 E) E n * (algebraMap (𝓞 E) E d)⁻¹ := by
    rw [← hnd, mul_inv_cancel_right₀ w713276]
  rw [hy']
  exact O.mul_mem _ _ (w566179 O n) (v400669 O (f d) hd)

end w020843

theorem w020843 : w938748 := fun _ _ _ =>
  ⟨w020843.v903242, fun O => ⟨w020843.w692591 O, fun ⟨v, w573381⟩ => w573381 ▸ w020843.w286886 v⟩⟩

end w439130.w893729.w052580
