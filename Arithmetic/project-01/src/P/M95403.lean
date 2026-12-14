module
public import P.M00393

noncomputable section
namespace w439130.w611278.w561494.w596350
open Dual Polynomial
open scoped NNReal

private theorem w107204 {x r : ℝ≥0} {a b : ℤ} {i j : ℕ} (hx : x ≠ 0) (hr : r ≠ 0)
    (h : x ^ a * r ^ i = x ^ b * r ^ j) (hij : i < j) : r ^ (j - i) = x ^ (a - b) := by
  have hj : r ^ j = r ^ i * r ^ (j - i) := by rw [← pow_add, Nat.add_sub_cancel' hij.le]
  rw [hj, mul_left_comm, mul_comm (x ^ a)] at h
  have h' := mul_left_cancel₀ (pow_ne_zero i hr) h
  rw [zpow_sub₀ hx, eq_div_iff (zpow_ne_zero b hx), mul_comm, h']

private theorem v560693 (s : w267866) (L : Subfield w687479) (π : w687479) (w378092 : w302273 s s.v L π)
    (E : IntermediateField L w687479) [FiniteDimensional L E] {y : w687479} (hy : y ∈ E) (hy0 : y ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ k ≤ Module.finrank L E ∧ ∃ m : ℤ, s.v y ^ k = s.v π ^ m := by
  classical
  unfold w302273 at w378092
  obtain ⟨-, w452736, -, w107972⟩ := w378092
  have w236690 : s.v π ≠ 0 := (Valuation.ne_zero_iff _).2 w452736
  have hvy : s.v y ≠ 0 := (Valuation.ne_zero_iff _).2 hy0
  let y' : E := ⟨y, hy⟩
  have hint : IsIntegral L y' := IsIntegral.of_finite L y'
  have hmonic : (minpoly L y').Monic := minpoly.monic hint
  have w795580 : (minpoly L y').natDegree ≤ Module.finrank L E := minpoly.natDegree_le y'
  set p := minpoly L y' with hp
  set D := p.natDegree with hD
  set a : ℕ → w687479 := fun i => algebraMap L w687479 (p.coeff i) * y ^ i with ha
  have w432456 : ∑ i ∈ Finset.range (D + 1), a i = 0 := by
    have h0 : aeval y' p = 0 := minpoly.aeval L y'
    have h1 : aeval (E.val y') p = 0 := by rw [aeval_algHom_apply, h0, map_zero]
    rw [aeval_eq_sum_range] at h1
    simpa [a, Algebra.smul_def] using h1
  have hcoeff : ∀ i, p.coeff i ≠ 0 → ∃ m : ℤ, s.v (algebraMap L w687479 (p.coeff i)) = s.v π ^ m := fun i hi =>
    w107972 _ (p.coeff i).2 (by simpa using hi)
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range (D + 1)) (fun i => s.v (a i)) ⟨D, by simp⟩
  have hlead : p.coeff D = 1 := hmonic.coeff_natDegree
  have htop : s.v (a D) ≠ 0 := by simp [a, hlead, hy0]
  have hj0 : s.v (a j) ≠ 0 := fun h => htop (le_antisymm (h ▸ hmax D (by simp)) zero_le')
  obtain ⟨i, hi, hij, heq⟩ : ∃ i ∈ Finset.range (D + 1), i ≠ j ∧ s.v (a i) = s.v (a j) := by
    by_contra w713276
    push_neg at w713276
    have hlt : ∀ i ∈ Finset.range (D + 1) \ {j}, s.v (a i) < s.v (a j) := by
      intro i hi
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
      exact lt_of_le_of_ne (hmax i hi.1) (w713276 i hi.1 hi.2)
    have := Valuation.map_sum_eq_of_lt s.v hj hlt
    rw [w432456, map_zero] at this
    exact hj0 this.symm
  have hci : p.coeff i ≠ 0 := fun h => hj0 (by rw [← heq]; simp [a, h])
  have hcj : p.coeff j ≠ 0 := fun h => hj0 (by simp [a, h])
  obtain ⟨m768693, hmi⟩ := hcoeff i hci
  obtain ⟨w353001, w242643⟩ := hcoeff j hcj
  have heq' : s.v π ^ m768693 * s.v y ^ i = s.v π ^ w353001 * s.v y ^ j := by
    simpa [a, map_mul, map_pow, hmi, w242643] using heq
  have w467582 : i ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have w185804 : j ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨j - i, by omega, by omega, m768693 - w353001, w107204 w236690 hvy heq' h⟩
  · exact ⟨i - j, by omega, by omega, w353001 - m768693, w107204 w236690 hvy heq'.symm h⟩

public theorem w188011 : w277483 := by
  intro s L π C w378092
  classical
  let E := IntermediateField.adjoin L (C : Set w687479)
  haveI : FiniteDimensional L E := IntermediateField.finiteDimensional_adjoin fun c _ =>
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).isIntegral).tower_top
  set N := (Module.finrank L E).factorial with w902749
  have hN : N ≠ 0 := Nat.factorial_ne_zero _
  have w761054 : ∀ y ∈ E, y ≠ 0 → ∃ m : ℤ, s.v y ^ N = s.v π ^ m := by
    intro y hy hy0
    obtain ⟨k, w532320, w453312, m, hm⟩ := v560693 s L π w378092 E hy hy0
    obtain ⟨l, hl⟩ := Nat.dvd_factorial w532320 w453312
    exact ⟨m * l, by rw [w902749, hl, pow_mul, hm, zpow_mul, zpow_natCast]⟩
  unfold w302273 at w378092
  obtain ⟨w193989, w452736, w237831, -⟩ := w378092
  have w236690 : s.v π ≠ 0 := (Valuation.ne_zero_iff _).2 w452736
  let H : AddSubgroup ℤ :=
    { carrier := {m | ∃ y ∈ E, y ≠ 0 ∧ s.v y ^ N = s.v π ^ m}
      add_mem' := fun ⟨y, hy, hy0, w895458⟩ ⟨z, hz, w333658, w172296⟩ => ⟨y * z, mul_mem hy hz, mul_ne_zero hy0 w333658,
        by rw [map_mul, mul_pow, w895458, w172296, zpow_add₀ w236690]⟩
      zero_mem' := ⟨1, one_mem _, one_ne_zero, by simp⟩
      neg_mem' := fun ⟨y, hy, hy0, w895458⟩ => ⟨y⁻¹, inv_mem hy, inv_ne_zero hy0,
        by rw [map_inv₀, inv_pow, w895458, zpow_neg]⟩ }
  obtain ⟨a, ha⟩ := Int.subgroup_cyclic H
  have w055025 : (N : ℤ) ∈ H := ⟨π, E.algebraMap_mem ⟨π, w193989⟩, w452736, by rw [zpow_natCast]⟩
  have hdvd : ∀ m ∈ H, a ∣ m := by
    intro m hm
    rw [ha, AddSubgroup.mem_closure_singleton] at hm
    obtain ⟨n, rfl⟩ := hm
    exact ⟨n, by rw [smul_eq_mul, mul_comm]⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hN (by exact_mod_cast zero_dvd_iff.1 (hdvd _ w055025))
  obtain ⟨y₀, hy₀, w480262, w905150⟩ : ∃ y ∈ E, y ≠ 0 ∧ s.v y ^ N = s.v π ^ a := by
    have : a ∈ H := by rw [ha]; exact AddSubgroup.subset_closure rfl
    exact this
  obtain ⟨y₁, e, hy₁, w150197, w097098, he0, w671045⟩ : ∃ (y₁ : w687479) (e : ℤ), y₁ ∈ E ∧ y₁ ≠ 0 ∧
      s.v y₁ ^ N = s.v π ^ e ∧ 0 < e ∧ ∀ m ∈ H, e ∣ m := by
    rcases lt_or_gt_of_ne ha0 with h | h
    · exact ⟨y₀⁻¹, -a, inv_mem hy₀, inv_ne_zero w480262, by rw [map_inv₀, inv_pow, w905150, zpow_neg], by omega,
        fun m hm => neg_dvd.2 (hdvd m hm)⟩
    · exact ⟨y₀, a, hy₀, w480262, w905150, h, hdvd⟩
  have w150887 : s.v y₁ < 1 := by
    by_contra w112245
    push_neg at w112245
    have h1 : 1 ≤ s.v y₁ ^ N := one_le_pow₀ w112245
    rw [w097098, ← Int.toNat_of_nonneg he0.le, zpow_natCast] at h1
    exact absurd h1 (not_le.2 (pow_lt_one₀ zero_le' w237831 (by omega)))
  refine ⟨E.toSubfield, y₁, fun c hc => E.algebraMap_mem ⟨c, hc⟩,
    fun c hc => IntermediateField.subset_adjoin L (C : Set w687479) hc, ?_⟩
  unfold w302273
  refine ⟨hy₁, w150197, w150887, fun y hy hy0 => ?_⟩
  obtain ⟨m, hm⟩ := w761054 y hy hy0
  obtain ⟨q, rfl⟩ := w671045 m ⟨y, hy, hy0, hm⟩
  refine ⟨q, (pow_left_inj₀ zero_le' zero_le' hN).1 ?_⟩
  rw [hm, zpow_mul, ← w097098, ← zpow_natCast, ← zpow_natCast (s.v y₁ ^ q), ← zpow_mul, ← zpow_mul, mul_comm]

end w439130.w611278.w561494.w596350
