import P.M39105
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.House

noncomputable section
namespace w403962.w578840
open w439130 w439130.w845435
open NumberField Polynomial IntermediateField Module WithZero w439130.D

variable {K : Type} [Field K] [NumberField K]

private lemma w725725 {F : Type*} [Field F] (v : AbsoluteValue F ℝ)
    {Q : F[X]} (hQ : Q ≠ 0) {α : F} (h : Q.eval α = 0) :
    v Q.leadingCoeff * max (v α) 1 ≤ 2 * ⨆ k : Fin (Q.natDegree + 1), v (Q.coeff k) := by
  set n := Q.natDegree
  set M := ⨆ k : Fin (n + 1), v (Q.coeff k)
  have hM : ∀ k ≤ n, v (Q.coeff k) ≤ M := fun k hk =>
    Finite.le_ciSup_of_le (⟨k, by omega⟩ : Fin (n + 1)) le_rfl
  have hlead : v Q.leadingCoeff ≤ M := hM n le_rfl
  have w308160 : 0 < v Q.leadingCoeff := v.pos (leadingCoeff_ne_zero.mpr hQ)
  rcases le_or_gt (v α) 1 with hα | hα
  · rw [max_eq_right hα, mul_one]
    linarith
  · rw [max_eq_left hα.le]
    have hsum : Q.leadingCoeff * α ^ n = -∑ i ∈ Finset.range n, Q.coeff i * α ^ i := by
      rw [eval_eq_sum_range, Finset.sum_range_succ] at h
      rw [Polynomial.leadingCoeff]
      linear_combination h
    set r := v α
    have h1 : v Q.leadingCoeff * r ^ n ≤ M * ∑ i ∈ Finset.range n, r ^ i := by
      calc v Q.leadingCoeff * r ^ n = v (Q.leadingCoeff * α ^ n) := by
            rw [map_mul, map_pow]
        _ = v (∑ i ∈ Finset.range n, Q.coeff i * α ^ i) := by
            rw [hsum, AbsoluteValue.map_neg]
        _ ≤ ∑ i ∈ Finset.range n, v (Q.coeff i * α ^ i) := v.sum_le _ _
        _ ≤ ∑ i ∈ Finset.range n, M * r ^ i := by
            gcongr with i hi
            rw [map_mul, map_pow]
            exact mul_le_mul_of_nonneg_right (hM i (by simp at hi; omega)) (by positivity)
        _ = M * ∑ i ∈ Finset.range n, r ^ i := by rw [Finset.mul_sum]
    have hg := geom_sum_mul r n
    have w931902 : 0 < M := lt_of_lt_of_le w308160 hlead
    have hrn : 0 < r ^ n := by positivity
    have h2 : v Q.leadingCoeff * (r - 1) * r ^ n < M * r ^ n := by
      calc v Q.leadingCoeff * (r - 1) * r ^ n = v Q.leadingCoeff * r ^ n * (r - 1) := by ring
        _ ≤ M * (∑ i ∈ Finset.range n, r ^ i) * (r - 1) :=
            mul_le_mul_of_nonneg_right h1 (by linarith)
        _ = M * (r ^ n - 1) := by rw [mul_assoc, hg]
        _ < M * r ^ n := by nlinarith
    have h3 : v Q.leadingCoeff * (r - 1) < M := lt_of_mul_lt_mul_right h2 hrn.le
    nlinarith

private lemma w583702 {F : Type*} [Field F]
    {v : AbsoluteValue F ℝ} (w573381 : IsNonarchimedean v) {Q : F[X]} (hQ : Q ≠ 0) {α : F}
    (h : Q.eval α = 0) :
    v Q.leadingCoeff * max (v α) 1 ≤ ⨆ k : Fin (Q.natDegree + 1), v (Q.coeff k) := by
  set n := Q.natDegree
  set M := ⨆ k : Fin (n + 1), v (Q.coeff k)
  have hM : ∀ k ≤ n, v (Q.coeff k) ≤ M := fun k hk =>
    Finite.le_ciSup_of_le (⟨k, by omega⟩ : Fin (n + 1)) le_rfl
  have hlead : v Q.leadingCoeff ≤ M := hM n le_rfl
  have hl : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQ
  rcases le_or_gt (v α) 1 with hα | hα
  · rw [max_eq_right hα, mul_one]
    exact hlead
  · rw [max_eq_left hα.le]
    have hsum : Q.leadingCoeff * α ^ n = -∑ i ∈ Finset.range n, Q.coeff i * α ^ i := by
      rw [eval_eq_sum_range, Finset.sum_range_succ] at h
      rw [Polynomial.leadingCoeff]
      linear_combination h
    set r := v α
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := by
      rcases Nat.eq_zero_or_eq_succ_pred n with h0 | h0
      · rw [h0, pow_zero, mul_one, Finset.range_zero, Finset.sum_empty, neg_zero] at hsum
        exact absurd hsum hl
      · exact ⟨_, h0⟩
    have w713276 : (Finset.range n).Nonempty := ⟨0, by simp [hm]⟩
    have h1 : v Q.leadingCoeff * (r * r ^ m) ≤ M * r ^ m := by
      calc v Q.leadingCoeff * (r * r ^ m) = v (Q.leadingCoeff * α ^ n) := by
            rw [map_mul, map_pow, hm, pow_succ, mul_comm (r ^ m) r]
        _ = v (∑ i ∈ Finset.range n, Q.coeff i * α ^ i) := by
            rw [hsum, AbsoluteValue.map_neg]
        _ ≤ (Finset.range n).sup' w713276 (fun i => v (Q.coeff i * α ^ i)) :=
            w573381.apply_sum_le_sup w713276
        _ ≤ M * r ^ m := by
            refine Finset.sup'_le w713276 _ fun i hi => ?_
            have hi' : i ≤ m := by simp at hi; omega
            rw [map_mul, map_pow]
            exact mul_le_mul (hM i (by omega)) (pow_le_pow_right₀ hα.le hi') (by positivity)
              (lt_of_lt_of_le (v.pos hl) hlead).le
    have hrm : 0 < r ^ m := by positivity
    have : v Q.leadingCoeff * r * r ^ m ≤ M * r ^ m := by rw [mul_assoc]; exact h1
    exact le_of_mul_le_mul_right this hrm

private lemma w316845 {F : Type*} [Field F] (v : AbsoluteValue F ℝ) (c α : F) :
    ⨆ i, v ((c • ![α, 1]) i) = v c * max (v α) 1 := by
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  rw [← Real.mul_iSup_of_nonneg (v.nonneg c)]
  congr 1
  apply le_antisymm
  · exact ciSup_le fun i => by fin_cases i <;> simp
  · exact max_le (Finite.le_ciSup_of_le 0 (by simp)) (Finite.le_ciSup_of_le 1 (by simp))

open Height AdmissibleAbsValues in
private lemma w194494 {F : Type*} [Field F] [Height.AdmissibleAbsValues F]
    {Q : F[X]} (hQ : Q ≠ 0) {α : F} (h : Q.eval α = 0) :
    Height.mulHeight₁ α ≤ 2 ^ Height.totalWeight F *
      Height.mulHeight (fun k : Fin (Q.natDegree + 1) => Q.coeff k) := by
  have hl : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQ
  have hx : (fun k : Fin (Q.natDegree + 1) => Q.coeff k) ≠ 0 := fun H => by
    have := congrFun H (Fin.last _)
    simp only [Fin.val_last, Pi.zero_apply] at this
    exact hl this
  have hy : Q.leadingCoeff • ![α, 1] ≠ 0 := fun H => by
    simpa [hl] using congrFun H 1
  rw [mulHeight₁_eq_mulHeight, ← mulHeight_smul_eq_mulHeight _ hl, mulHeight_eq hy,
    mulHeight_eq hx]
  simp only [w316845]
  rw [← mul_assoc]
  have w075085 : (archAbsVal.map fun v : AbsoluteValue F ℝ => v Q.leadingCoeff * max (v α) 1).prod ≤
      2 ^ totalWeight F * (archAbsVal.map fun v : AbsoluteValue F ℝ =>
        ⨆ k : Fin (Q.natDegree + 1), v (Q.coeff k)).prod := by
    have h2 : (2 : ℝ) ^ totalWeight F = (archAbsVal.map fun _ : AbsoluteValue F ℝ =>
        (2 : ℝ)).prod := by
      rw [Multiset.map_const', Multiset.prod_replicate, totalWeight]
    rw [h2, ← Multiset.prod_map_mul]
    exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => by positivity)
      fun v _ => w725725 v hQ h
  have hnon : ∏ᶠ v : nonarchAbsVal (K := F), v.val Q.leadingCoeff * max (v.val α) 1 ≤
      ∏ᶠ v : nonarchAbsVal (K := F), ⨆ k : Fin (Q.natDegree + 1), v.val (Q.coeff k) :=
    finprod_le_finprod₀ (by fun_prop)
      (fun v => mul_nonneg (v.val.nonneg _) (le_max_of_le_right zero_le_one)) (by fun_prop) fun v =>
      w583702 (isNonarchimedean _ v.prop) hQ h
  have h0 : 0 ≤ (archAbsVal.map fun v : AbsoluteValue F ℝ => v Q.leadingCoeff * max (v α) 1).prod :=
    Multiset.prod_map_nonneg fun v _ => mul_nonneg (v.nonneg _) (le_max_of_le_right zero_le_one)
  exact mul_le_mul w075085 hnon (finprod_nonneg fun _ => by positivity) (h0.trans w075085)

private lemma w268050 {ι : Type*} [Finite ι] {a : ι → 𝓞 K} (ha : a ≠ 0)
    {Λ : ℝ} (hΛ : ∀ i, Real.log (max 1 (house (a i : K))) ≤ Λ) :
    Height.mulHeight (fun i => (a i : K)) ≤ Real.exp Λ ^ finrank ℚ K := by
  have ha' : (fun i => (a i : K)) ≠ 0 := fun H => ha (funext fun i => by
    simpa using congrFun H i)
  rw [NumberField.mulHeight_eq ha']
  have hN := absNorm_mul_finprod_finitePlace_eq_one ha
  have hfin : ∏ᶠ v : FinitePlace K, ⨆ i, v (a i : K) ≤ 1 := by
    have h0 : 0 ≤ ∏ᶠ v : FinitePlace K, ⨆ i, v (a i : K) :=
      finprod_nonneg fun v => Real.iSup_nonneg fun i => v.1.nonneg _
    have h1 : (1 : ℝ) ≤ (Ideal.span (Set.range a)).absNorm := by
      rcases Nat.eq_zero_or_pos (Ideal.span (Set.range a)).absNorm with h | h
      · rw [h, Nat.cast_zero, zero_mul] at hN
        exact absurd hN zero_ne_one
      · exact_mod_cast h
    nlinarith
  have hw : ∀ w : InfinitePlace K, ⨆ i, w (a i : K) ≤ Real.exp Λ := fun w => by
    have : Nonempty ι := (Function.ne_iff.mp ha).nonempty
    refine ciSup_le fun i => ?_
    rw [← InfinitePlace.norm_embedding_eq]
    calc ‖w.embedding (a i : K)‖ ≤ house (a i : K) := norm_embedding_le_house _ _
      _ ≤ max 1 (house (a i : K)) := le_max_right _ _
      _ ≤ Real.exp Λ := (Real.log_le_iff_le_exp (by positivity)).mp (hΛ i)
  have w075085 : ∏ w : InfinitePlace K, (⨆ i, w (a i : K)) ^ w.mult ≤ Real.exp Λ ^ finrank ℚ K := by
    calc ∏ w : InfinitePlace K, (⨆ i, w (a i : K)) ^ w.mult
        ≤ ∏ w : InfinitePlace K, Real.exp Λ ^ w.mult :=
          Finset.prod_le_prod₀ (fun w _ => pow_nonneg (Real.iSup_nonneg fun i => w.1.nonneg _) _)
            fun w _ => pow_le_pow_left₀ (Real.iSup_nonneg fun i => w.1.nonneg _) (hw w) _
      _ = Real.exp Λ ^ finrank ℚ K := by
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  calc (∏ w : InfinitePlace K, (⨆ i, w (a i : K)) ^ w.mult) *
        ∏ᶠ v : FinitePlace K, ⨆ i, v (a i : K)
      ≤ Real.exp Λ ^ finrank ℚ K * 1 :=
        mul_le_mul w075085 hfin (finprod_nonneg fun v => Real.iSup_nonneg fun i => v.1.nonneg _)
          (by positivity)
    _ = Real.exp Λ ^ finrank ℚ K := mul_one _

theorem w566735 {P : (𝓞 K)[X]} {Λ : ℝ} (hP0 : P ≠ 0)
    (hP : ∀ k, Real.log (max 1 (house ((P.coeff k : 𝓞 K) : K))) ≤ Λ) {t₀ : K}
    (h : (P.map (algebraMap (𝓞 K) K)).eval t₀ = 0) : w351061.ht t₀ ≤ Λ + 1 := by
  set Q := P.map (algebraMap (𝓞 K) K)
  have hinj : Function.Injective (algebraMap (𝓞 K) K) := FaithfulSMul.algebraMap_injective _ _
  have hQ : Q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hP0
  set a : Fin (Q.natDegree + 1) → 𝓞 K := fun k => P.coeff k
  have hQa : (fun k : Fin (Q.natDegree + 1) => Q.coeff k) = fun k => (a k : K) := by
    funext k
    simp [Q, a, coeff_map]
  have ha : a ≠ 0 := fun H => by
    have hx : (fun k : Fin (Q.natDegree + 1) => Q.coeff k) ≠ 0 := fun H' =>
      (leadingCoeff_ne_zero.mpr hQ) (by
        have := congrFun H' (Fin.last _)
        simp only [Fin.val_last, Pi.zero_apply] at this
        exact this)
    apply hx
    rw [hQa, H]
    funext k
    simp
  have hmul := w194494 hQ h
  rw [hQa] at hmul
  have hb := w268050 ha (fun k => hP k)
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have w895881 : Height.totalWeight K = finrank ℚ K := totalWeight_eq_finrank K
  have hbound : Height.mulHeight₁ t₀ ≤ (2 * Real.exp Λ) ^ finrank ℚ K := by
    rw [mul_pow, ← w895881]
    exact hmul.trans (mul_le_mul_of_nonneg_left (w895881 ▸ hb) (by positivity))
  have w463900 : Height.logHeight₁ t₀ ≤ finrank ℚ K * (Real.log 2 + Λ) := by
    rw [Height.logHeight₁_eq_log_mulHeight₁]
    calc Real.log (Height.mulHeight₁ t₀) ≤ Real.log ((2 * Real.exp Λ) ^ finrank ℚ K) :=
          Real.log_le_log (Height.mulHeight₁_pos _) hbound
      _ = finrank ℚ K * (Real.log 2 + Λ) := by
          rw [Real.log_pow, Real.log_mul (by norm_num) (Real.exp_pos Λ).ne', Real.log_exp]
  rw [w351061.ht, div_le_iff₀ hd]
  have := Real.log_two_lt_d9
  nlinarith

end w403962.w578840
