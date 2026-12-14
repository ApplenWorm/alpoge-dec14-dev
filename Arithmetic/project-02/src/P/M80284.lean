import P.M31198

namespace w439130.w705092.w541206.w911996

open Polynomial

section Lemmas

variable {K₁ K : Type} [Field K₁] [Field K] [Algebra K₁ K]

private lemma w734833 {R : Type} [CommRing R] [Algebra R K] {h z : K} {M j : ℕ}
    (a b : ℕ → R) (hz : z = ∑ i ∈ Finset.range M, algebraMap R K (a i) * h ^ i)
    (w004750 : z * h ^ j = ∑ i ∈ Finset.range (j + 1), algebraMap R K (b i) * h ^ i) : IsIntegral R z := by
  set N : Submodule R K := Submodule.span R (Set.range fun k : Fin (M + j + 1) => h ^ (k : ℕ)) with hN
  have w462571 : ∀ k, k < M + j + 1 → h ^ k ∈ N := fun k hk => Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
  have w220495 : ∀ (r : R) k, k < M + j + 1 → algebraMap R K r * h ^ k ∈ N := by
    intro r k hk
    rw [← Algebra.smul_def]
    exact N.smul_mem r (w462571 k hk)
  have hgen : ∀ k, k < M + j + 1 → z * h ^ k ∈ N := by
    intro k hk
    by_cases hkj : k < j
    · rw [hz, Finset.sum_mul]
      refine N.sum_mem fun i hi => ?_
      rw [mul_assoc, ← pow_add]
      exact w220495 _ _ (by simp at hi; omega)
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hkj)
      rw [pow_add, ← mul_assoc, w004750, Finset.sum_mul]
      refine N.sum_mem fun i hi => ?_
      rw [mul_assoc, ← pow_add]
      exact w220495 _ _ (by simp at hi; omega)
  have hle : N ≤ N.comap (LinearMap.mulLeft R z) := by
    rw [hN, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact hgen k k.2
  refine isIntegral_of_smul_mem_submodule N ?_ (Submodule.fg_span (Set.finite_range _)) z
    fun n hn => by simpa using hle hn
  rw [Submodule.ne_bot_iff]
  exact ⟨1, by simpa using w462571 0 (by omega), one_ne_zero⟩

private lemma w612671 (A : Type) [CommRing A] [Algebra A K₁] [Algebra A K]
    [IsScalarTower A K₁ K] (V : ValuationSubring K)
    (hA : ∀ x : K₁, V.valuation (algebraMap K₁ K x) ≤ 1 → ∃ a : A, algebraMap A K₁ a = x)
    [Algebra.IsAlgebraic K₁ K] {h : K} (hh : V.valuation h ≤ 1) :
    ∃ d : K, IsIntegral A d ∧ IsIntegral A (d * h) ∧ V.valuation d = 1 := by
  set P := minpoly K₁ h with hP
  set n := P.natDegree with hn
  have w022361 : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral h)
  set w : ℕ → _ := fun i => V.valuation (algebraMap K₁ K (P.coeff i)) with hw
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image (Finset.range (n + 1)) w ⟨n, by simp⟩
  have hwn : w n = 1 := by simp [hw, hn, w022361.coeff_natDegree]
  set c := algebraMap K₁ K (P.coeff i₀) with hc
  have hc0 : c ≠ 0 := by
    intro h0
    have := hmax n (by simp)
    rw [hwn] at this
    simp [hw, ← hc, h0] at this
  have hq : ∀ i, V.valuation (algebraMap K₁ K (P.coeff i / P.coeff i₀)) ≤ 1 := by
    intro i
    rw [map_div₀, map_div₀, ← hc]
    by_cases hi : i ≤ n
    · exact div_le_one_of_le₀ (hmax i (by simp; omega)) zero_le
    · rw [P.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  choose w342685 hqa using fun i => hA _ (hq i)
  set Q : ℕ → K := fun i => algebraMap A K (w342685 i) with hQ
  have hQ' : ∀ i, Q i = algebraMap K₁ K (P.coeff i) * c⁻¹ := by
    intro i
    simp only [hQ, IsScalarTower.algebraMap_apply A K₁ K, hqa, hc]
    rw [map_div₀, div_eq_mul_inv]
  have w715335 : ∀ i, V.valuation (Q i) ≤ 1 := fun i => by
    simp only [hQ, IsScalarTower.algebraMap_apply A K₁ K, hqa]
    exact hq i
  set T := (Finset.range (n + 1)).filter (fun i => V.valuation (Q i) = 1) with hT
  have w843353 : i₀ ∈ T := by
    refine Finset.mem_filter.2 ⟨hi₀, ?_⟩
    rw [hQ', ← hc, mul_inv_cancel₀ hc0, map_one]
  set j := T.max' ⟨i₀, w843353⟩ with hj
  have w415066 : j ∈ T := T.max'_mem _
  have w871645 : V.valuation (Q j) = 1 := (Finset.mem_filter.1 w415066).2
  have hjn : j ≤ n := by
    have := (Finset.mem_filter.1 w415066).1
    simp at this
    omega
  have hgt : ∀ i, j < i → V.valuation (Q i) < 1 := by
    intro i hi
    by_cases w660186 : i ≤ n
    · refine lt_of_le_of_ne (w715335 i) fun he => ?_
      have : i ∈ T := Finset.mem_filter.2 ⟨by simp; omega, he⟩
      exact absurd (T.le_max' i this) (by omega)
    · rw [hQ', P.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  have hsum : ∑ l ∈ Finset.range (j + (n + 1)), Q l * h ^ l = 0 := by
    calc ∑ l ∈ Finset.range (j + (n + 1)), Q l * h ^ l
        = (∑ l ∈ Finset.range (j + (n + 1)), P.coeff l • h ^ l) * c⁻¹ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hQ', Algebra.smul_def]
          ring
      _ = 0 := by
          rw [← aeval_eq_sum_range' (by omega), hP, minpoly.aeval, zero_mul]
  rw [Finset.sum_range_add] at hsum
  set d := ∑ i ∈ Finset.range (n + 1), Q (j + i) * h ^ i with hd
  have hdj : d * h ^ j = -∑ l ∈ Finset.range j, Q l * h ^ l := by
    refine eq_neg_of_add_eq_zero_right (Eq.trans ?_ hsum)
    congr 1
    rw [hd, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_add]
    ring
  refine ⟨d, ?_, ?_, ?_⟩
  · refine w734833 (h := h) (M := n + 1) (j := j) (fun i => w342685 (j + i))
      (fun i => if i < j then -w342685 i else 0) rfl ?_
    rw [hdj, Finset.sum_range_succ, ite_eq_right (lt_irrefl j), map_zero, zero_mul, add_zero,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ite_eq_left (Finset.mem_range.1 hi), map_neg, neg_mul]
  · refine w734833 (h := h) (M := n + 1 + 1) (j := j)
      (fun i => if i = 0 then 0 else w342685 (j + (i - 1)))
      (fun i => if i = 0 then 0 else -w342685 (i - 1)) ?_ ?_
    · rw [Finset.sum_range_succ', ite_eq_left rfl, map_zero, zero_mul, add_zero, hd, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ite_eq_right (Nat.succ_ne_zero i), Nat.add_sub_cancel, pow_succ]
      ring
    · rw [mul_right_comm, hdj, Finset.sum_range_succ', ite_eq_left rfl, map_zero, zero_mul, add_zero,
        neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ite_eq_right (Nat.succ_ne_zero i), Nat.add_sub_cancel, map_neg, pow_succ]
      ring
  · rw [hd, Finset.sum_range_succ', add_zero, pow_zero, mul_one, add_comm]
    rw [Valuation.map_add_eq_of_lt_left _ ?_, w871645]
    rw [w871645]
    refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
    rw [map_mul]
    calc V.valuation (Q (j + (i + 1))) * V.valuation (h ^ (i + 1))
        ≤ V.valuation (Q (j + (i + 1))) * 1 := by
          gcongr
          rw [map_pow]
          exact pow_le_one' hh _
      _ < 1 := by rw [mul_one]; exact hgt _ (by omega)

private lemma w710883 (A : Type) [CommRing A] [IsDomain A]
    [Algebra A K₁] [IsFractionRing A K₁] [IsIntegrallyClosed A] [Algebra A K] [IsScalarTower A K₁ K]
    [FiniteDimensional K₁ K] [Algebra.IsSeparable K₁ K] {y : K} (hy : Algebra.adjoin K₁ {y} = ⊤)
    (w771466 : IsIntegral A y) {c : K} (hc : IsIntegral A c) :
    aeval y (derivative (minpoly K₁ y)) * c ∈ Algebra.adjoin A {y} := by
  have hmem : c ∈ (Algebra.traceForm K₁ K).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin A {y})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro b hb
    have hle : Algebra.adjoin A {y} ≤ integralClosure A K :=
      Algebra.adjoin_le (Set.singleton_subset_iff.2 w771466)
    have w741401 : IsIntegral A b := hle hb
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1
      (Algebra.isIntegral_trace (L := K₁) (hc.mul w741401))
    rw [Algebra.traceForm_apply, Submodule.mem_one]
    exact ⟨a, ha⟩
  rw [traceForm_dualSubmodule_adjoin A K₁ hy w771466, Submodule.mem_smul_pointwise_iff_exists] at hmem
  obtain ⟨b, hb, hbc⟩ := hmem
  rw [← hbc, smul_eq_mul]
  by_cases hu : aeval y (derivative (minpoly K₁ y)) = 0
  · rw [hu, zero_mul]
    exact zero_mem _
  · rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul]
    exact hb

private lemma w502434 (A : Type) [CommRing A] [IsDomain A]
    [Algebra A K₁] [IsFractionRing A K₁] [IsIntegrallyClosed A] [Algebra A K] [IsScalarTower A K₁ K]
    (V : ValuationSubring K) (hA : ∀ a : A, V.valuation (algebraMap A K a) ≤ 1) {y : K}
    (hyV : V.valuation y ≤ 1) (G : A[X]) (hG : G.Monic) (w432456 : aeval y G = 0)
    (w197245 : V.valuation (aeval y (derivative G)) = 1) :
    V.valuation (aeval y (derivative (minpoly K₁ y))) = 1 := by
  have hle : ∀ p : A[X], V.valuation (aeval y p) ≤ 1 := by
    intro p
    rw [aeval_eq_sum_range]
    refine V.valuation.map_sum_le fun i _ => ?_
    rw [Algebra.smul_def, map_mul, map_pow]
    exact mul_le_one' (hA _) (pow_le_one' hyV _)
  have w771466 : IsIntegral A y := ⟨G, hG, by rwa [← aeval_def]⟩
  have : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective A K).2 <| by
    rw [IsScalarTower.algebraMap_eq A K₁ K]
    exact (algebraMap K₁ K).injective.comp (IsFractionRing.injective A K₁)
  obtain ⟨Q, hQ⟩ := minpoly.isIntegrallyClosed_dvd w771466 w432456
  have w871966 : aeval y (derivative G) = aeval y (derivative (minpoly A y)) * aeval y Q := by
    rw [hQ, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
  have w159613 : aeval y (derivative (minpoly K₁ y)) = aeval y (derivative (minpoly A y)) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' K₁ w771466, derivative_map, aeval_map_algebraMap]
  rw [w159613]
  refine le_antisymm (hle _) ?_
  calc (1 : _) = V.valuation (aeval y (derivative (minpoly A y))) * V.valuation (aeval y Q) := by
        rw [← map_mul, ← w871966, w197245]
    _ ≤ V.valuation (aeval y (derivative (minpoly A y))) * 1 := by gcongr; exact hle Q
    _ = V.valuation (aeval y (derivative (minpoly A y))) := mul_one _

private lemma w794692 {y : K} (hgen : IntermediateField.adjoin K₁ {y} = ⊤)
    (G : K₁[X]) (hG : G.Monic) (w432456 : aeval y G = 0) (w197245 : aeval y (derivative (minpoly K₁ y)) ≠ 0) :
    FiniteDimensional K₁ K ∧ Algebra.IsSeparable K₁ K ∧ Algebra.adjoin K₁ {y} = ⊤ := by
  have hint : IsIntegral K₁ y := ⟨G, hG, by rwa [← aeval_def]⟩
  let e : IntermediateField.adjoin K₁ {y} ≃ₐ[K₁] K :=
    (IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv
  have hfd : FiniteDimensional K₁ (IntermediateField.adjoin K₁ {y}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have w440339 : IsSeparable K₁ y := by
    rw [IsSeparable, Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hint)]
    intro h0
    rw [h0, map_zero] at w197245
    exact w197245 rfl
  have hsep : Algebra.IsSeparable K₁ (IntermediateField.adjoin K₁ {y}) :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable K₁ K).2 w440339
  refine ⟨e.toLinearEquiv.finiteDimensional, AlgEquiv.Algebra.isSeparable e, ?_⟩
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, hgen,
    IntermediateField.top_toSubalgebra]

private lemma w316335 (A : Type) [CommRing A] [Algebra A K] (V : ValuationSubring K)
    (hA : ∀ a : A, V.valuation (algebraMap A K a) ≤ 1) {y : K} (hy1 : V.valuation (y - 1) < 1) {s : K}
    (hs : s ∈ Algebra.adjoin A {y}) :
    V.valuation s ≤ 1 ∧ ∃ a : A, V.valuation (s - algebraMap A K a) < 1 := by
  induction hs using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    refine ⟨?_, 1, by rwa [map_one]⟩
    have : x = (x - 1) + 1 := by ring
    rw [this]
    exact (Valuation.map_add _ _ _).trans (max_le hy1.le (by simp))
  | algebraMap a => exact ⟨hA a, a, by simp⟩
  | add x z _ _ hx hz =>
    obtain ⟨hx1, a, ha⟩ := hx
    obtain ⟨w922698, b, hb⟩ := hz
    refine ⟨(Valuation.map_add _ _ _).trans (max_le hx1 w922698), a + b, ?_⟩
    have : x + z - algebraMap A K (a + b) = (x - algebraMap A K a) + (z - algebraMap A K b) := by
      rw [map_add]
      ring
    rw [this]
    exact Valuation.map_add_lt _ ha hb
  | mul x z _ _ hx hz =>
    obtain ⟨hx1, a, ha⟩ := hx
    obtain ⟨w922698, b, hb⟩ := hz
    refine ⟨by rw [map_mul]; exact mul_le_one' hx1 w922698, a * b, ?_⟩
    have : x * z - algebraMap A K (a * b) =
        (x - algebraMap A K a) * z + algebraMap A K a * (z - algebraMap A K b) := by
      rw [map_mul]
      ring
    rw [this]
    apply Valuation.map_add_lt
    · rw [map_mul]
      calc _ ≤ V.valuation (x - algebraMap A K a) * 1 := by gcongr
        _ < 1 := by rw [mul_one]; exact ha
    · rw [map_mul]
      calc _ ≤ 1 * V.valuation (z - algebraMap A K b) := by gcongr; exact hA a
        _ < 1 := by rw [one_mul]; exact hb

end Lemmas

theorem w113376 : w332347 := by
  intro K₁ K _ _ _ V y F hgen w295639 w639332 w432456 w197245 hy1 h hh
  set A := V.comap (algebraMap K₁ K) with w948971
  let _ : Algebra A K := ((algebraMap K₁ K).comp A.subtype).toAlgebra
  have : IsScalarTower A K₁ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have w010422 : ∀ a : A, V.valuation (algebraMap A K a) ≤ 1 := fun a =>
    (V.valuation_le_one_iff _).2 a.2
  have w955385 : ∀ x : K₁, V.valuation (algebraMap K₁ K x) ≤ 1 → ∃ a : A, algebraMap A K₁ a = x :=
    fun x hx => ⟨⟨x, (V.valuation_le_one_iff _).1 hx⟩, rfl⟩
  have hlift : F ∈ Polynomial.lifts (algebraMap A K₁) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    obtain ⟨a, ha⟩ := w955385 _ ((V.valuation_le_one_iff _).2 (w639332 n))
    exact ⟨a, ha⟩
  obtain ⟨G, w927910, -, w723505⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift w295639
  have w312585 : aeval y G = 0 := by rw [← w432456, ← w927910, aeval_map_algebraMap]
  have w871966 : V.valuation (aeval y (derivative G)) = 1 := by
    rw [← w197245, ← w927910, derivative_map, aeval_map_algebraMap]
  have w771466 : IsIntegral A y := ⟨G, w723505, by rwa [← aeval_def]⟩
  have hyV : V.valuation y ≤ 1 := by
    have : y = (y - 1) + 1 := by ring
    rw [this]
    exact (Valuation.map_add _ _ _).trans (max_le hy1.le (by simp))
  have w221907 := w502434 (K₁ := K₁) A V w010422 hyV G w723505 w312585 w871966
  set u := aeval y (derivative (minpoly K₁ y)) with hu
  have w407867 : u ≠ 0 := by
    intro h0
    rw [h0, map_zero] at w221907
    exact zero_ne_one w221907
  obtain ⟨hfd, hsep, hadj⟩ := w794692 hgen F w295639 w432456 w407867
  have := hfd
  have := hsep
  have w527667 : V.valuation h ≤ 1 := (V.valuation_le_one_iff h).2 hh
  obtain ⟨d, hd, w954294, w672845⟩ := w612671 (K₁ := K₁) A V w955385 w527667
  obtain ⟨hs1, a1, w350689⟩ :=
    w316335 A V w010422 hy1 (w710883 (K₁ := K₁) A hadj w771466 hd)
  obtain ⟨-, a2, w158765⟩ :=
    w316335 A V w010422 hy1 (w710883 (K₁ := K₁) A hadj w771466 w954294)
  have hud : V.valuation (u * d) = 1 := by rw [map_mul, w221907, w672845, one_mul]
  have w568033 : V.valuation (algebraMap A K a1) = 1 := by
    rw [← hud]
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap, hud]
    exact w350689
  have w523964 : algebraMap A K a1 ≠ 0 := by
    intro h0
    rw [h0, map_zero] at w568033
    exact zero_ne_one w568033
  refine ⟨algebraMap A K₁ a2 / algebraMap A K₁ a1, ?_⟩
  have w036682 : h - algebraMap K₁ K (algebraMap A K₁ a2 / algebraMap A K₁ a1) =
      ((algebraMap A K a1 - u * d) * h + (u * (d * h) - algebraMap A K a2)) / algebraMap A K a1 := by
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    field_simp
    ring
  rw [w036682, map_div₀, w568033, div_one]
  apply Valuation.map_add_lt
  · rw [map_mul]
    calc V.valuation (algebraMap A K a1 - u * d) * V.valuation h
        ≤ V.valuation (algebraMap A K a1 - u * d) * 1 := by gcongr
      _ < 1 := by rw [mul_one, Valuation.map_sub_swap]; exact w350689
  · exact w158765

end w439130.w705092.w541206.w911996
