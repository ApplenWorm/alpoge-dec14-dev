module
public import P.M36319

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField Height

variable {K : Type} [Field K] [NumberField K]

private theorem w691142 {n : ℕ} {x : Fin n → K} (hx : x ≠ 0) :
    w126728 x = mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl

private theorem w188399 {n : ℕ} {x : Fin n → K} (hx : x ≠ 0) :
    v818239 x = logHeight x / (Module.finrank ℚ K : ℝ) := by
  rw [v818239, w691142 hx, logHeight_eq_log_mulHeight]

private theorem w653572 (a : K) :
    w819823 ![a] = logHeight₁ a / (Module.finrank ℚ K : ℝ) := by
  have w713276 : (![1, a] : Fin 2 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  change v818239 ![1, a] = _
  rw [w188399 w713276, logHeight₁_eq_logHeight, logHeight_swap]

private theorem w570976 : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
  exact_mod_cast Module.finrank_pos

private theorem w869381 (v : FinitePlace K) {x : K} (h : 1 < v x) :
    (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤ v x := by
  rw [← FinitePlace.norm_embedding_eq v x] at h ⊢
  set y := FinitePlace.embedding v.maximalIdeal x
  have hy : Valued.v y ≠ 0 := by
    intro h0
    have : ‖y‖ = 0 := by rw [FinitePlace.norm_def, h0]; simp
    rw [this] at h
    exact absurd h (by norm_num)
  have key : (Ideal.absNorm v.maximalIdeal.asIdeal : NNReal) ≤
      WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero v.maximalIdeal) (Valued.v y) := by
    rw [WithZeroMulInt.toNNReal_neg_apply _ hy]
    conv_lhs => rw [← zpow_one (Ideal.absNorm v.maximalIdeal.asIdeal : NNReal)]
    apply zpow_le_zpow_right₀ (HeightOneSpectrum.one_lt_absNorm_nnreal v.maximalIdeal).le
    simpa [← Int.sub_one_lt_iff, sub_self, ← toAdd_one, Multiplicative.toAdd_lt,
      WithZero.lt_unzero_iff] using Valued.toNormedField.one_lt_norm_iff.1 h
  rw [FinitePlace.norm_def]
  exact_mod_cast key

private theorem w295333 (x : K) :
    ∑ᶠ v : FinitePlace K, Real.posLog (v x) ≤ logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have : 0 ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.posLog (v x) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  linarith

private theorem w815677 (v : FinitePlace K) {a : K} (ha : a ≠ 0) :
    (if v a ≠ 1 then Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) ≤
      Real.posLog (v a) + Real.posLog (v a⁻¹) := by
  have h0 : 0 ≤ Real.posLog (v a) := Real.posLog_nonneg
  have w918091 : 0 ≤ Real.posLog (v a⁻¹) := Real.posLog_nonneg
  have hN : (0 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    have := HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
    exact_mod_cast (Nat.zero_lt_one.trans this)
  split_ifs with h1
  · have hpos : 0 < v a := FinitePlace.pos_iff.2 ha
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · have hinv : 1 < v a⁻¹ := by rw [map_inv₀]; exact one_lt_inv₀ hpos |>.2 hlt
      have hle := Real.log_le_log hN (w869381 v hinv)
      have e : Real.posLog (v a⁻¹) = Real.log (v a⁻¹) :=
        Real.posLog_eq_log (by rw [abs_of_pos (by linarith)]; exact hinv.le)
      rw [← e] at hle
      linarith
    · have hle := Real.log_le_log hN (w869381 v hgt)
      have e : Real.posLog (v a) = Real.log (v a) :=
        Real.posLog_eq_log (by rw [abs_of_pos hpos]; exact hgt.le)
      rw [← e] at hle
      linarith
  · linarith

private theorem w988515 {a : K} (ha : a ≠ 0) :
    (∑ᶠ v : FinitePlace K, if v a ≠ 1 then
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) / (Module.finrank ℚ K : ℝ) ≤
      2 * w819823 ![a] := by
  have hS : (Function.mulSupport fun v : FinitePlace K => v a).Finite :=
    FinitePlace.hasFiniteMulSupport ha
  have hf : Function.HasFiniteSupport fun v : FinitePlace K =>
      (if v a ≠ 1 then Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) := by
    refine hS.subset fun v w573381 => ?_
    by_contra h
    exact w573381 (by simp only [Function.mem_mulSupport, ne_eq, not_not] at h; simp [h])
  have hg1 : Function.HasFiniteSupport fun v : FinitePlace K => Real.posLog (v a) := by
    refine hS.subset fun v w573381 => ?_
    by_contra h
    exact w573381 (by simp only [Function.mem_mulSupport, ne_eq, not_not] at h; simp [h])
  have hg2 : Function.HasFiniteSupport fun v : FinitePlace K => Real.posLog (v a⁻¹) := by
    refine hS.subset fun v w573381 => ?_
    by_contra h
    exact w573381 (by simp only [Function.mem_mulSupport, ne_eq, not_not] at h; simp [map_inv₀, h])
  have hsum : (∑ᶠ v : FinitePlace K, if v a ≠ 1 then
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) ≤
      ∑ᶠ v : FinitePlace K, (Real.posLog (v a) + Real.posLog (v a⁻¹)) :=
    finsum_le_finsum hf (hg1.add hg2) fun v => w815677 v ha
  rw [finsum_add_distrib hg1 hg2] at hsum
  have h1 := w295333 a
  have h2 := w295333 a⁻¹
  rw [logHeight₁_inv] at h2
  rw [w653572, div_le_iff₀ w570976]
  have hd := w570976 (K := K)
  rw [show 2 * (logHeight₁ a / (Module.finrank ℚ K : ℝ)) * (Module.finrank ℚ K : ℝ) =
    2 * logHeight₁ a by field_simp]
  linarith

theorem w103222 : w763193 := by
  intro K _ _
  have hd := w570976 (K := K)
  refine ⟨fun a b => ?_, fun a i _ => ?_, fun a b => ?_, fun n x i j hj => ?_,
    fun a ha => w988515 ha⟩
  · rw [w653572, w653572, w653572, ← add_div]
    exact div_le_div_of_nonneg_right (logHeight₁_mul_le a b) hd.le
  · rw [w653572, w653572, logHeight₁_zpow, mul_div_assoc]
    congr 1
    rw [Nat.cast_natAbs, Int.cast_abs]
  · rw [w653572, w653572, w653572]
    have h := logHeight₁_add_le a b
    rw [NumberField.totalWeight_eq_finrank] at h
    rw [div_le_iff₀ hd]
    have e : (logHeight₁ a / (Module.finrank ℚ K : ℝ) + logHeight₁ b / (Module.finrank ℚ K : ℝ) +
        Real.log 2) * (Module.finrank ℚ K : ℝ) =
        (Module.finrank ℚ K : ℝ) * Real.log 2 + logHeight₁ a + logHeight₁ b := by
      field_simp
      ring
    rw [e]
    exact h
  · have hx : x ≠ 0 := fun h => hj (by rw [h]; rfl)
    have hc : (![x i, x j] : Fin 2 → K) = x ∘ ![i, j] := by
      ext k
      fin_cases k <;> rfl
    rw [w653572, logHeight₁_div_eq_logHeight, hc, w188399 hx]
    exact div_le_div_of_nonneg_right (logHeight_comp_le _ _) hd.le

end w439130.v447140.v804606
