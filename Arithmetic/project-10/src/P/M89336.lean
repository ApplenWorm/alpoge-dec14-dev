module
public import P.M59555
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.NumberTheory.RamificationInertia.Valuation
public import Mathlib.FieldTheory.Galois.IsGaloisGroup

@[expose] public section

namespace w439130.w966260.w738162
open NumberField IsDedekindDomain w439130.w966260.Core

section
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : HeightOneSpectrum (𝓞 L))

abbrev w087148 : Subgroup (L ≃ₐ[ℚ] L) := w.asIdeal.inertia (L ≃ₐ[ℚ] L)

abbrev w847113 : IntermediateField ℚ L := FixedPoints.intermediateField (w087148 w)

instance : IsGaloisGroup (w087148 w) (𝓞 (w847113 w)) (𝓞 L) :=
  IsGaloisGroup.of_isFractionRing (w087148 w) (𝓞 (w847113 w)) (𝓞 L) (w847113 w) L

def w271174 (A : Type) [CommRing A] [IsDomain A] [Algebra A (𝓞 L)] [Algebra.IsIntegral A (𝓞 L)] :
    HeightOneSpectrum A where
  asIdeal := w.asIdeal.under A
  isPrime := inferInstance
  ne_bot := Ideal.under_ne_bot A w.ne_bot

instance (A : Type) [CommRing A] [IsDomain A] [Algebra A (𝓞 L)] [Algebra.IsIntegral A (𝓞 L)] :
    w.asIdeal.LiesOver (w271174 w A).asIdeal := ⟨rfl⟩

theorem w669818 (g : L ≃ₐ[ℚ] L) (hg : g ∈ w087148 w) : w827422 w g := by
  intro y hy
  obtain ⟨n, d, hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer (K := L) (v := w) y hy
  have hd : (d : 𝓞 L) ∉ w.asIdeal := d.prop
  have hgd : g • (d : 𝓞 L) ∉ w.asIdeal := fun h => hd (by
    simpa using sub_mem h (hg (d : 𝓞 L)))
  have h1 : g y * g (algebraMap (𝓞 L) L d) = g (algebraMap (𝓞 L) L n) := by rw [← map_mul, hnd]
  have key : (g y - y) * algebraMap (𝓞 L) L ((d : 𝓞 L) * g • (d : 𝓞 L)) =
      algebraMap (𝓞 L) L ((g • n - n) * d - n * (g • (d : 𝓞 L) - d)) := by
    have e1 : algebraMap (𝓞 L) L (g • (d : 𝓞 L)) = g (algebraMap (𝓞 L) L d) := rfl
    have e2 : algebraMap (𝓞 L) L (g • n) = g (algebraMap (𝓞 L) L n) := rfl
    simp only [map_mul, map_sub, e1, e2]
    linear_combination (algebraMap (𝓞 L) L d) * h1 - g (algebraMap (𝓞 L) L d) * hnd
  have w573381 : w.valuation L (algebraMap (𝓞 L) L ((d : 𝓞 L) * g • (d : 𝓞 L))) = 1 :=
    (HeightOneSpectrum.valuation_eq_one_iff_notMem (v := w) (K := L)).mpr
      fun h => (w.isPrime.mem_or_mem h).elim hd hgd
  have hlt : w.valuation L (algebraMap (𝓞 L) L ((g • n - n) * d - n * (g • (d : 𝓞 L) - d))) < 1 :=
    (HeightOneSpectrum.valuation_lt_one_iff_mem (K := L) w
    ((g • n - n) * d - n * (g • (d : 𝓞 L) - d))).mpr
    (sub_mem (Ideal.mul_mem_right _ _ (hg n)) (Ideal.mul_mem_left _ _ (hg (d : 𝓞 L))))
  rw [← key, map_mul, w573381, mul_one] at hlt
  exact hlt

theorem w844979 {A K : Type} [CommRing A] [IsDedekindDomain A] [Algebra A (𝓞 L)]
    [Module.IsTorsionFree A (𝓞 L)] [Field K] [Algebra K L] [Algebra A K] [IsFractionRing A K]
    [Algebra A L] [IsScalarTower A K L] [IsScalarTower A (𝓞 L) L] (v : HeightOneSpectrum A)
    [w.asIdeal.LiesOver v.asIdeal] (x : K) :
    v121985 w (algebraMap K L x) =
      (v.asIdeal.ramificationIdx' w.asIdeal : ℤ) * -WithZero.log (v.valuation K x) := by
  rw [v121985, ← HeightOneSpectrum.valuation_liesOver L v w x, WithZero.log_pow, nsmul_eq_mul]
  ring

theorem w468239 (q : ℕ) (h : Over w q) : w.asIdeal.under ℤ = Ideal.span {(q : ℤ)} := by
  haveI := Fact.mk h.1
  refine ((Int.ideal_span_isMaximal_of_prime q).eq_of_le (Ideal.IsPrime.ne_top inferInstance) ?_).symm
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_natCast]
  exact h.2

theorem w768599 (q : ℕ) (h : Over w q) :
    v121985 w (q : L) = ((w271174 w ℤ).asIdeal.ramificationIdx' w.asIdeal : ℤ) := by
  have hq : (q : ℤ) ≠ 0 := by exact_mod_cast h.1.ne_zero
  have w107972 : (w271174 w ℤ).valuation ℚ (q : ℚ) = WithZero.exp (-1 : ℤ) := by
    rw [show (q : ℚ) = algebraMap ℤ ℚ (q : ℤ) by simp, HeightOneSpectrum.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_singleton _ hq (w468239 w q h)
  have := w844979 w (w271174 w ℤ) (q : ℚ)
  rw [map_natCast, w107972, WithZero.log_exp] at this
  rw [this]
  ring

theorem w382062 :
    ((w271174 w ℤ).asIdeal.ramificationIdx' w.asIdeal : ℕ) = Nat.card (w087148 w) := by
  rw [Ideal.ramificationIdx'_eq_ramificationIdx (w271174 w ℤ).asIdeal w.asIdeal (w271174 w ℤ).ne_bot,
    ← Ideal.ramificationIdxIn_eq_ramificationIdx (w271174 w ℤ).asIdeal w.asIdeal (L ≃ₐ[ℚ] L),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[ℚ] L) (w271174 w ℤ).asIdeal w.asIdeal]

theorem w234990 :
    ((w271174 w (𝓞 (w847113 w))).asIdeal.ramificationIdx' w.asIdeal : ℕ) =
      Nat.card (w087148 w) := by
  have htop : w.asIdeal.inertia (w087148 w) = ⊤ :=
    (Subgroup.eq_top_iff' _).mpr fun h x => h.2 x
  rw [Ideal.ramificationIdx'_eq_ramificationIdx (w271174 w (𝓞 (w847113 w))).asIdeal w.asIdeal
      (w271174 w _).ne_bot,
    ← Ideal.ramificationIdxIn_eq_ramificationIdx (w271174 w (𝓞 (w847113 w))).asIdeal
      w.asIdeal (w087148 w),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := w087148 w)
      (w271174 w (𝓞 (w847113 w))).asIdeal w.asIdeal, htop, Subgroup.card_top]

end

theorem w595053 : w864755 := by
  intro L _ _ _ w q y w257393 hfix
  have w716559 : y ∈ w847113 w := fun g => hfix g (w669818 w g g.2)
  let x : w847113 w := ⟨y, w716559⟩
  let v := w271174 w (𝓞 (w847113 w))
  have h1 := w844979 w v x
  have h2 := w768599 w q w257393
  rw [w382062, ← w234990] at h2
  have w713276 : ((v.asIdeal.ramificationIdx' w.asIdeal : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot
  refine ⟨-WithZero.log (v.valuation (w847113 w) x), ?_⟩
  have hy : algebraMap (w847113 w) L x = y := rfl
  rw [w628036, ← hy, h1, h2, Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _ w713276]

end w439130.w966260.w738162
