import P.M82975
set_option autoImplicit false

namespace w341306.w744651
open NumberField IsDedekindDomain
theorem v509008 {L : Type} [Field L] (O : ValuationSubring L) {x : L} (h : IsIntegral ℤ x) : x ∈ O := by
  obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (h.tower_top (A := O))
  exact z.2
theorem gen {R L : Type} [CommRing R] [Field L] [Algebra R L] (N : R) (u : IsUnit (algebraMap R L N)) (y : L)
    (h : ∀ O : ValuationSubring L, O.valuation (algebraMap R L N) = 1 → y ∈ O) : ∃ e : ℕ, IsIntegral R (algebraMap R L N ^ e * y) := by
  let _ : Algebra (Localization.Away N) L := (IsLocalization.Away.lift N u).toAlgebra
  have : IsScalarTower R (Localization.Away N) L := .of_algebraMap_eq fun r => (IsLocalization.Away.lift_eq N u r).symm
  have hy : IsIntegral (Localization.Away N) y := by
    by_contra n
    have : IsIntegrallyClosedIn (integralClosure (Localization.Away N) L).toSubring L := inferInstanceAs (IsIntegrallyClosedIn (integralClosure (Localization.Away N) L) L)
    obtain ⟨V, le, hV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (integralClosure (Localization.Away N) L).toSubring) (x := y) n
    have q : ∀ s, V.valuation (algebraMap (Localization.Away N) L s) ≤ 1 := fun s => (V.valuation_le_one_iff _).2 (le isIntegral_algebraMap)
    have e := congrArg (algebraMap (Localization.Away N) L) (IsLocalization.Away.mul_invSelf (S := Localization.Away N) N)
    rw [map_mul, map_one] at e
    refine hV (h V ?_)
    rw [IsScalarTower.algebraMap_apply R (Localization.Away N) L]
    refine (q _).antisymm ?_
    rw [← map_one V.valuation, ← e, map_mul]
    exact mul_le_of_le_one_right' (q _)
  obtain ⟨⟨_, e, rfl⟩, hm⟩ := hy.exists_multiple_integral_of_isLocalization (Submonoid.powers N) y
  exact ⟨e, by rwa [Submonoid.smul_def, Algebra.smul_def, map_pow] at hm⟩
theorem v122109 (L : Type) [Field L] [CharZero L] (N : ℕ) (y : L) (w314287 : 0 < N) :
    (∀ O : ValuationSubring L, O.valuation (N : L) = 1 → y ∈ O) ↔ ∃ e : ℕ, IsIntegral ℤ ((N : L) ^ e * y) := by
  refine ⟨fun h => ?_, fun ⟨e, h⟩ O o => ?_⟩
  · rw [← map_natCast (algebraMap ℤ L)] at h ⊢
    exact gen _ (by simpa using w314287.ne') y h
  · have q := (O.valuation_le_one_iff _).2 (v509008 O h)
    rwa [map_mul, map_pow, o, one_pow, one_mul, O.valuation_le_one_iff] at q
theorem v224196 (K : Type) [Field K] [NumberField K] (O : ValuationSubring K) : O = ⊤ ∨ ∃ v : HeightOneSpectrum (𝓞 K), O = (v.valuation K).valuationSubring := by
  let φ : 𝓞 K →+* O := (algebraMap (𝓞 K) K).codRestrict O fun a => v509008 O a.isIntegral_coe
  let P := (IsLocalRing.maximalIdeal O).comap φ
  have hP : ∀ a, a ∈ P ↔ O.valuation (algebraMap (𝓞 K) K a) < 1 := fun a => O.valuation_lt_one_iff (φ a)
  have le : ∀ a, O.valuation (algebraMap (𝓞 K) K a) ≤ 1 := fun a => O.valuation_le_one (φ a)
  have key : ∀ (x : K) (a d : 𝓞 K), d ∉ P → x * algebraMap (𝓞 K) K d = algebraMap (𝓞 K) K a → O.valuation x = O.valuation (algebraMap (𝓞 K) K a) := fun x a d n e => by
    rw [← e, map_mul, (le d).antisymm (not_lt.1 fun q => n ((hP d).2 q)), mul_one]
  by_cases z : P = ⊥
  · refine .inl (top_unique fun x _ => ?_)
    obtain ⟨⟨a, d⟩, e⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) x
    exact (O.valuation_le_one_iff x).1 ((key x a d (fun q => nonZeroDivisors.ne_zero d.2 (Ideal.mem_bot.1 (z ▸ q))) e).trans_le (le a))
  let v : HeightOneSpectrum (𝓞 K) := ⟨P, inferInstance, z⟩
  refine .inr ⟨v, le_antisymm (fun x hx => ?_) fun x hx => ?_⟩
  · refine le_of_not_gt fun q : 1 < v.valuation K x => ?_
    have i : v.valuation K x⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ q
    obtain ⟨a, d, e⟩ := v.exists_primeCompl_mul_eq_of_integer x⁻¹ i.le
    have m : a ∈ P := (v.valuation_lt_one_iff_mem (K := K) a).1 (by
      refine lt_of_le_of_lt ?_ i
      show v.valuation K (algebraMap (𝓞 K) K a) ≤ _
      rw [← e, map_mul]
      exact mul_le_of_le_one_right' (v.valuation_le_one d.1))
    have w := (key _ a d d.2 e).trans_lt ((hP a).1 m)
    have x0 : x ≠ 0 := fun x0 => by simp [x0] at q
    rw [map_inv₀, inv_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 x0))] at w
    exact w.not_ge ((O.valuation_le_one_iff x).2 hx)
  · obtain ⟨a, d, e⟩ := v.exists_primeCompl_mul_eq_of_integer x hx
    exact (O.valuation_le_one_iff x).1 ((key x a d d.2 e).trans_le (le a))
theorem v395425 (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) (v : HeightOneSpectrum (𝓞 K)) (h : v ∈ S) :
    (v.valuation K).valuationSubring.valuation ((∏ w ∈ S, Ideal.absNorm w.asIdeal : ℕ) : K) ≠ 1 := by
  obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem (fun w : HeightOneSpectrum (𝓞 K) => Ideal.absNorm w.asIdeal) h
  have m : ((Ideal.absNorm v.asIdeal * c : ℕ) : 𝓞 K) ∈ v.asIdeal := by
    rw [Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
  have q := (v.valuation_lt_one_iff_mem (K := K) _).2 m
  rw [e, Ne, ← (v.valuation K).isEquiv_valuation_valuationSubring.eq_one_iff_eq_one, ← map_natCast (algebraMap (𝓞 K) K)]
  exact q.ne
end w341306.w744651
theorem w341306.w340862 : w341306.w625984 := ⟨w341306.w744651.v122109, fun K _ _ => ⟨w341306.w744651.v224196 K, w341306.w744651.v395425 K⟩⟩
