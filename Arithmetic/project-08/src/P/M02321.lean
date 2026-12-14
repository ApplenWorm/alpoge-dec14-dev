module
public import P.M44073
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.NumberTheory.NumberField.ProductFormula

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module

section Local

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

private lemma w094742 {x : F} (hx : x ≠ 0) :
    v.valuation F x = WithZero.exp (-w698702 v x) := by
  rw [w698702, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx)]

private lemma w075886 {x : F} (hx : x ≠ 0) (n : ℕ) : w601363 v x n ↔ (n : ℤ) ≤ w698702 v x := by
  rw [w601363, w094742 v hx, WithZero.exp_le_exp, neg_le_neg_iff]

private lemma w241310 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w698702 v (x * y) = w698702 v x + w698702 v y := by
  simp only [w698702, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma w978745 (x : F) (k : ℕ) : w698702 v (x ^ k) = k * w698702 v x := by
  simp only [w698702, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private lemma v491841 {x : F} (hx : x ≠ 0) :
    v.valuation F x = 1 ↔ w698702 v x = 0 := by
  rw [w094742 v hx, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero]

private lemma w312105 {x : F} (hx : x ≠ 0) (h : w601363 v x 0) : 0 ≤ w698702 v x := by
  simpa using (w075886 v hx 0).1 h

private lemma w092171 (k : ℕ) (hk : (k : F) ≠ 0) : 0 ≤ w698702 v (k : F) := by
  refine w312105 v hk ?_
  have h := v.valuation_le_one (K := F) (k : 𝓞 F)
  simpa [w601363] using h

private lemma w343844 (x : F) : w601363 v x 0 ↔ x ∈ (v.valuation F).integer := by
  simp [w601363, Valuation.mem_integer_iff]

private lemma w248858 {W : WeierstrassCurve F} (h : w737083 v W) :
    w601363 v W.c₄ 0 ∧ w601363 v W.c₆ 0 ∧ w601363 v W.Δ 0 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  rw [w343844] at h₁ h₂ h₃ h₄ h₆
  rw [w343844, w343844, w343844]
  let W₀ : WeierstrassCurve (v.valuation F).integer := ⟨⟨_, h₁⟩, ⟨_, h₂⟩, ⟨_, h₃⟩, ⟨_, h₄⟩, ⟨_, h₆⟩⟩
  have hW : W₀.map (v.valuation F).integer.subtype = W := by
    ext <;> rfl
  rw [← hW, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, WeierstrassCurve.map_Δ]
  exact ⟨W₀.c₄.2, W₀.c₆.2, W₀.Δ.2⟩

private lemma w040570 : 0 ≤ w698702 v (1728 : F) ∧ w698702 v (1728 : F) ≤ 6 * w698702 v (6 : F) := by
  have w353514 := w092171 v 27 (by norm_num)
  have h1728 := w092171 v 1728 (by norm_num)
  have h : (1728 : F) * 27 = 6 ^ 6 := by norm_num
  have h' := congrArg (w698702 v) h
  rw [w241310 v (by norm_num) (by norm_num), w978745] at h'
  push_cast at w353514 h1728 h'
  constructor <;> omega

private lemma w144128 (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    ∃ n : ℕ, ∃ W', w116968 v W W' ∧ ¬ w601363 v W'.Δ (n + 1) := by
  obtain ⟨ϖ, hϖ⟩ := v.valuation_exists_uniformizer F
  have w845218 : ϖ ≠ 0 := by
    intro h
    rw [h, map_zero] at hϖ
    exact WithZero.exp_ne_zero hϖ.symm
  have w783453 : w698702 v ϖ = 1 := by simp [w698702, hϖ]
  set N : ℕ := (w698702 v W.a₁).natAbs + (w698702 v W.a₂).natAbs + (w698702 v W.a₃).natAbs +
    (w698702 v W.a₄).natAbs + (w698702 v W.a₆).natAbs with hN
  have hc : ϖ ^ N ≠ 0 := pow_ne_zero _ w845218
  have key : ∀ (k : ℕ) (y : F), 1 ≤ k → -(N : ℤ) ≤ w698702 v y → w601363 v ((ϖ ^ N) ^ k * y) 0 := by
    intro k y hk hy
    by_cases hy0 : y = 0
    · simp [w601363, hy0]
    rw [w075886 v (mul_ne_zero (pow_ne_zero _ hc) hy0), w241310 v (pow_ne_zero _ hc) hy0,
      w978745, w978745, w783453]
    have : (N : ℤ) ≤ (k : ℤ) * ((N : ℤ) * 1) := by nlinarith
    push_cast
    omega
  let C : WeierstrassCurve.VariableChange F := ⟨(Units.mk0 _ hc)⁻¹, 0, 0, 0⟩
  have w792005 : ((C.u⁻¹ : Fˣ) : F) = ϖ ^ N := by simp [C]
  refine ⟨(w698702 v (C • W).Δ).toNat, C • W, ⟨⟨C, rfl⟩, ?_⟩, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := key 1 W.a₁ le_rfl (by omega)
      simpa [WeierstrassCurve.variableChange_a₁, w792005, C] using this
    · have := key 2 W.a₂ (by norm_num) (by omega)
      simpa [WeierstrassCurve.variableChange_a₂, w792005, C] using this
    · have := key 3 W.a₃ (by norm_num) (by omega)
      simpa [WeierstrassCurve.variableChange_a₃, w792005, C] using this
    · have := key 4 W.a₄ (by norm_num) (by omega)
      simpa [WeierstrassCurve.variableChange_a₄, w792005, C] using this
    · have := key 6 W.a₆ (by norm_num) (by omega)
      simpa [WeierstrassCurve.variableChange_a₆, w792005, C] using this
  · have w870431 : (C • W).Δ ≠ 0 := by
      rw [WeierstrassCurve.variableChange_Δ]
      exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hΔ
    rw [w075886 v w870431]
    omega

private lemma w173766 {W W' : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (w857313 : W.c₆ ≠ 0) (hW' : w116968 v W W') (w159613 : ¬ w601363 v W'.Δ (w029572 v W + 1)) :
    w698702 v W.Δ = w029572 v W + 12 * w914237 v W ∧
      w698702 v W'.c₄ = w033364 v W ∧ w698702 v W'.c₆ = w932616 v W ∧
      0 ≤ w033364 v W ∧ 0 ≤ w932616 v W := by
  obtain ⟨⟨C, rfl⟩, hint⟩ := hW'
  have hu : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  have w870431 : (C • W).Δ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ hu) hΔ
  have w060483 : (C • W).c₄ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_c₄]
    exact mul_ne_zero (pow_ne_zero _ hu) hc₄
  have w518427 : (C • W).c₆ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_c₆]
    exact mul_ne_zero (pow_ne_zero _ hu) w857313
  obtain ⟨i₄, i₆, w224350⟩ := w248858 v hint
  have w665457 := w312105 v w060483 i₄
  have w217643 := w312105 v w518427 i₆
  have w546415 := w312105 v w870431 w224350
  have hle : w698702 v (C • W).Δ ≤ w029572 v W := by
    rw [w075886 v w870431] at w159613
    push_cast at w159613
    omega
  have w112245 : (w029572 v W : ℤ) ≤ w698702 v (C • W).Δ := by
    have hmem : (w698702 v (C • W).Δ).toNat ∈
        {n : ℕ | ∃ W', w116968 v W W' ∧ ¬ w601363 v W'.Δ (n + 1)} := by
      refine ⟨C • W, ⟨⟨C, rfl⟩, hint⟩, ?_⟩
      rw [w075886 v w870431]
      omega
    have := Nat.sInf_le hmem
    rw [← w029572] at this
    omega
  have w534402 := congrArg (w698702 v) (WeierstrassCurve.variableChange_Δ W C)
  have e₄ := congrArg (w698702 v) (WeierstrassCurve.variableChange_c₄ W C)
  have e₆ := congrArg (w698702 v) (WeierstrassCurve.variableChange_c₆ W C)
  rw [w241310 v (pow_ne_zero _ hu) hΔ, w978745] at w534402
  rw [w241310 v (pow_ne_zero _ hu) hc₄, w978745] at e₄
  rw [w241310 v (pow_ne_zero _ hu) w857313, w978745] at e₆
  push_cast at w534402 e₄ e₆
  have hs : w914237 v W = -w698702 v ((C.u : F))⁻¹ := by
    unfold w914237
    omega
  simp only [w033364, w932616, hs]
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩


end Local

variable {F : Type} [Field F] [NumberField F]

private lemma w907638 (y : F) (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) y).union
    (HeightOneSpectrum.Support.finite (𝓞 F) y⁻¹)).subset fun v w573381 => ?_
  rcases lt_or_gt_of_ne w573381 with h | h
  · right
    change 1 < v.valuation F y⁻¹
    rw [map_inv₀]
    exact (one_lt_inv₀ ((Valuation.pos_iff _).2 hy)).2 h
  · exact Or.inl h

private lemma w471238 (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (h4 : W.c₄ ≠ 0)
    (w911673 : W.c₆ ≠ 0) : ∃ S : Finset (HeightOneSpectrum (𝓞 F)), ∀ v ∉ S,
      w029572 v W = 0 ∧ v405730 v W = 0 ∧ w033364 v W = 0 ∧ w932616 v W = 0 ∧
      w291182 v W = 0 ∧ w698702 v (6 : F) = 0 ∧
      v.valuation F (w420111 W / 1728) = 1 ∧ v.valuation F (w420111 W / 1728 - 1) = 1 := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hx : w420111 W / 1728 ≠ 0 := div_ne_zero (div_ne_zero (pow_ne_zero _ h4) hΔ) h1728
  have hx1 : w420111 W / 1728 - 1 ≠ 0 := by
    have e : w420111 W / 1728 - 1 = W.c₆ ^ 2 / (1728 * W.Δ) := by
      rw [w420111, div_div, div_sub_one (mul_ne_zero hΔ h1728), mul_comm W.Δ]
      congr 1
      linear_combination -W.c_relation
    rw [e]
    exact div_ne_zero (pow_ne_zero _ w911673) (mul_ne_zero h1728 hΔ)
  set L : List F := [W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, W.Δ, W.c₄, W.c₆, 1728, 6, w420111 W / 1728,
    w420111 W / 1728 - 1] with hL
  have hfin : (⋃ y ∈ {y | y ∈ L}, {v : HeightOneSpectrum (𝓞 F) |
      y ≠ 0 ∧ v.valuation F y ≠ 1}).Finite := by
    refine (L.finite_toSet).biUnion fun y _ => ?_
    by_cases hy : y = 0
    · simp [hy]
    · exact (w907638 y hy).subset fun v w573381 => w573381.2
  refine ⟨hfin.toFinset, fun v w573381 => ?_⟩
  have hu : ∀ y ∈ L, y ≠ 0 → v.valuation F y = 1 := by
    intro y hy hy0
    by_contra w713276
    exact w573381 (hfin.mem_toFinset.2 (Set.mem_biUnion hy ⟨hy0, w713276⟩))
  have hint : ∀ y ∈ L, w601363 v y 0 := by
    intro y hy
    by_cases hy0 : y = 0
    · simp [w601363, hy0]
    · simp [w601363, hu y hy hy0]
  have o : ∀ y ∈ L, y ≠ 0 → w698702 v y = 0 := fun y hy hy0 =>
    (v491841 v hy0).1 (hu y hy hy0)
  have w546415 := o W.Δ (by simp [hL]) hΔ
  have w413218 := o W.c₄ (by simp [hL]) h4
  have w939991 := o W.c₆ (by simp [hL]) w911673
  have w322000 := o 1728 (by simp [hL]) h1728
  have w144229 := o 6 (by simp [hL]) (by norm_num)
  have w159613 : w029572 v W = 0 := by
    refine Nat.eq_zero_of_le_zero (Nat.sInf_le ?_)
    refine ⟨W, ⟨⟨1, (one_smul _ _).symm⟩, hint _ (by simp [hL]), hint _ (by simp [hL]),
      hint _ (by simp [hL]), hint _ (by simp [hL]), hint _ (by simp [hL])⟩, ?_⟩
    rw [w075886 v hΔ, w546415]
    norm_num
  have hs : w914237 v W = 0 := by simp [w914237, w546415, w159613]
  refine ⟨w159613, by simp [v405730, w159613], by simp [w033364, w413218, hs],
    by simp [w932616, w939991, hs], by simp [w291182, w033364, w932616, w413218, w939991, hs, w159613, w322000],
    w144229, hu _ (by simp [hL]) hx, hu _ (by simp [hL]) hx1⟩

private lemma v083101 {x : WithZero (Multiplicative ℤ)} (hx : x ≠ 0) :
    (WithZero.unzero hx).toAdd = WithZero.log x := by
  cases x with
  | zero => exact absurd rfl hx
  | coe a => rfl

private lemma w734433 (v : HeightOneSpectrum (𝓞 F)) {c : F} (hc : c ≠ 0) :
    log ‖FinitePlace.embedding v c‖ =
      -((w698702 v c : ℝ) * log (Ideal.absNorm v.asIdeal)) := by
  have w573381 : v.valuation F c ≠ 0 := (v.valuation F).ne_zero_iff.mpr hc
  rw [FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ w573381, NNReal.coe_zpow,
    Real.log_zpow, v083101 w573381, w698702]
  push_cast
  ring

private lemma w178118 {c : F} (hc : c ≠ 0) :
    (Function.mulSupport fun v : HeightOneSpectrum (𝓞 F) => ‖FinitePlace.embedding v c‖).Finite ∧
      ∏ᶠ v : HeightOneSpectrum (𝓞 F), ‖FinitePlace.embedding v c‖ =
        |(Algebra.norm ℚ c : ℝ)|⁻¹ := by
  have key : (fun v : HeightOneSpectrum (𝓞 F) => ‖FinitePlace.embedding v c‖) =
      (fun w : FinitePlace F => w c) ∘ FinitePlace.equivHeightOneSpectrum.symm := by
    funext v
    exact (FinitePlace.equivHeightOneSpectrum_symm_apply v c).symm
  refine ⟨?_, ?_⟩
  · rw [key, Function.mulSupport_comp_eq_preimage]
    exact (FinitePlace.hasFiniteMulSupport hc).preimage
      FinitePlace.equivHeightOneSpectrum.symm.injective.injOn
  · have h := finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
      (f := fun w : FinitePlace F => w c)
    rw [FinitePlace.prod_eq_inv_abs_norm hc] at h
    push_cast at h
    rw [← h]
    exact congrArg (fun f => ∏ᶠ v, f v) key

private lemma w510707 {c : F} (hc : c ≠ 0) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) =>
        (w698702 v c : ℝ) * log (Ideal.absNorm v.asIdeal)).Finite ∧
      ∑ᶠ v : HeightOneSpectrum (𝓞 F), (w698702 v c : ℝ) * log (Ideal.absNorm v.asIdeal) =
        log |(Algebra.norm ℚ c : ℝ)| := by
  obtain ⟨hfin, w728137⟩ := w178118 hc
  have w990265 : (fun v : HeightOneSpectrum (𝓞 F) =>
      (w698702 v c : ℝ) * log (Ideal.absNorm v.asIdeal)) =
      fun v => -log ‖FinitePlace.embedding v c‖ := by
    funext v
    rw [w734433 v hc, neg_neg]
  rw [w990265]
  refine ⟨hfin.subset fun v w573381 => ?_, ?_⟩
  · intro h1
    apply w573381
    simp [show ‖FinitePlace.embedding v c‖ = 1 from h1]
  · rw [finsum_neg_distrib, ← Real.log_finprod fun v =>
      norm_pos_iff.mpr ((map_ne_zero _).mpr hc), w728137, Real.log_inv, neg_neg]

private lemma w209615 (v : HeightOneSpectrum (𝓞 F)) (m : ℕ) (hm : 0 < m)
    (h : v.valuation F (m : F) ≠ 1) : 1 ≤ w698702 v (m : F) := by
  have hm0 : (m : F) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have h0 := w092171 v m hm0
  have h1 : w698702 v (m : F) ≠ 0 := fun h' => h ((v491841 v hm0).2 h')
  omega

private lemma w981585 (m : ℕ) (hm : 0 < m) (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∑ v ∈ S, (w698702 v (m : F) : ℝ) * log (Ideal.absNorm v.asIdeal) ≤ finrank ℚ F * log m := by
  classical
  have hm0 : (m : F) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  obtain ⟨hfin, hsum⟩ := w510707 hm0
  have hnorm : (Algebra.norm ℚ (m : F) : ℝ) = (m : ℝ) ^ finrank ℚ F := by
    rw [← map_natCast (algebraMap ℚ F), Algebra.norm_algebraMap]
    push_cast
    rfl
  rw [hnorm, abs_of_nonneg (by positivity), Real.log_pow] at hsum
  have hnn : ∀ v : HeightOneSpectrum (𝓞 F),
      0 ≤ (w698702 v (m : F) : ℝ) * log (Ideal.absNorm v.asIdeal) := by
    intro v
    refine mul_nonneg (by exact_mod_cast w092171 v m hm0) (Real.log_nonneg ?_)
    have : Ideal.absNorm v.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  rw [← hsum, finsum_eq_sum_of_support_subset _ (s := S ∪ hfin.toFinset)
    (fun v w573381 => Finset.mem_union_right _ (hfin.mem_toFinset.2 w573381))]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    (fun v _ _ => hnn v)

private lemma w448721 : Height.logHeight₁ (1728 : F) ≤ finrank ℚ F * log 1728 := by
  have h := Height.logHeight₁_sum_le (K := F) (Finset.range 1728) (fun _ => (1 : F))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Height.logHeight₁_one,
    mul_zero, add_zero] at h
  rw [totalWeight_eq_finrank] at h
  push_cast at h
  exact h

private lemma w241174 (y : F) : ht y - log 1728 ≤ ht (y / 1728) := by
  have h := Height.logHeight₁_mul_le (1728 : F) (y / 1728)
  rw [mul_div_cancel₀ _ (by norm_num : (1728 : F) ≠ 0)] at h
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h1 := w448721 (F := F)
  unfold ht
  rw [sub_le_iff_le_add, div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  linarith

private lemma w398625 : w647290 (-1 : F) ≤ log 2 := by
  have h2 : ((2 : ℕ) : F) ≠ 0 := by norm_num
  set T := (w907638 ((2 : ℕ) : F) h2).toFinset
  have w181343 : {v : HeightOneSpectrum (𝓞 F) | v.valuation F (-1) ≠ 1 ∨
      v.valuation F (-1 - 1) ≠ 1} = {v | v.valuation F ((2 : ℕ) : F) ≠ 1} := by
    ext v
    have : (-1 - 1 : F) = -((2 : ℕ) : F) := by norm_num
    simp [this, Valuation.map_neg]
  have hsum : (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (-1) ≠ 1 ∨
      v.valuation F (-1 - 1) ≠ 1), log (Ideal.absNorm v.asIdeal)) =
      ∑ v ∈ T, log (Ideal.absNorm v.asIdeal) := by
    change (∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F (-1) ≠ 1 ∨
      v.valuation F (-1 - 1) ≠ 1}, log (Ideal.absNorm v.asIdeal)) = _
    rw [w181343]
    exact finsum_mem_eq_finite_toFinset_sum _ _
  have hle : ∑ v ∈ T, log (Ideal.absNorm v.asIdeal) ≤
      ∑ v ∈ T, (w698702 v ((2 : ℕ) : F) : ℝ) * log (Ideal.absNorm v.asIdeal) := by
    refine Finset.sum_le_sum fun v w573381 => ?_
    have hv' : v.valuation F ((2 : ℕ) : F) ≠ 1 := by simpa [T] using w573381
    have h1 : (1 : ℝ) ≤ w698702 v ((2 : ℕ) : F) := by
      exact_mod_cast w209615 v 2 (by norm_num) hv'
    nlinarith [Real.log_natCast_nonneg (Ideal.absNorm v.asIdeal)]
  have hS := w981585 (F := F) 2 (by norm_num) T
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold w647290
  rw [hsum, div_le_iff₀ hd]
  rw [show ((2 : ℕ) : ℝ) = 2 by norm_num] at hS
  linarith

private lemma w756995 (ε E h G I w029086 w399263 w201609 O D J : ℝ) (hε0 : 0 < ε) (hε : ε < 1 / 5)
    (hG : 0 ≤ G) (hO : O ≤ log 6) (hloc : I + G ≤ w029086 + w399263 + w201609 + 4 * O) (hD : D ≤ h + G)
    (hA : 3 * w029086 ≤ h + G) (hB : 2 * w399263 ≤ h + G + log 2) (w552858 : h ≤ (1 + ε) * I + E)
    (w513829 : J ≤ h) (w463900 : log 2 / 2 + 4 * log 6 ≤ 8) :
    (1 - 5 * ε) / 6 * max D J ≤ (1 + ε) * (w201609 + 8) + E := by
  have hmax : max D J ≤ h + G := max_le hD (by linarith)
  have hc : 0 ≤ (1 - 5 * ε) / 6 := by linarith
  have h1 : 0 ≤ 1 + ε := by linarith
  have key : (1 - 5 * ε) / 6 * (h + G) ≤ (1 + ε) * (w201609 + 8) + E := by
    nlinarith [mul_le_mul_of_nonneg_left hloc h1, mul_le_mul_of_nonneg_left hA h1,
      mul_le_mul_of_nonneg_left hB h1, mul_le_mul_of_nonneg_left hO h1,
      mul_le_mul_of_nonneg_left w463900 h1, mul_nonneg hε0.le hG]
  exact (mul_le_mul_of_nonneg_left hmax hc).trans key

private lemma w155355 : log 2 / 2 + 4 * log 6 ≤ 8 := by
  have h2 := Real.log_two_lt_d9
  have w243946 : log (9 / 8) ≤ 9 / 8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have w004267 : log 9 = 3 * log 2 + log (9 / 8) := by
    rw [show (9 : ℝ) = 2 ^ 3 * (9 / 8) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; norm_num
  have h3 : log 9 = 2 * log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num
  have w911673 : log 6 = log 2 + log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  nlinarith

theorem w369344 : w340536 := by
  intro d ε A hε0 hε w552858 w274997 w323015 w159584 F _ _ hd W hΔ
  have w463900 := w155355
  have w667311 : 0 < log 2 := Real.log_pos (by norm_num)
  have w599581 : log 2 ≤ log 6 := Real.log_le_log (by norm_num) (by norm_num)
  have w372449 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hwt : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) :=
    fun v => Real.log_natCast_nonneg _
  have hCf : 0 ≤ w372971 W :=
    div_nonneg (finsum_nonneg fun v => mul_nonneg (Nat.cast_nonneg _) (hwt v)) w372449.le
  by_cases w217862 : W.c₄ = 0 ∨ W.c₆ = 0
  · have hS := w159584 F W hΔ w217862
    have hE : -((1 + ε) * log 2) ≤ A * (1 + log |(discr F : ℝ)|) := by
      have h1 := w552858 F hd (-1) (by norm_num) (by norm_num)
      have h0 : ht (-1 : F) = 0 := by simp [ht, Height.logHeight₁_neg]
      have h2 := w398625 (F := F)
      nlinarith
    have w513829 : ht (w420111 W) - log 1728 ≤ 0 := by
      rcases w217862 with h4 | w911673
      · have : w420111 W = 0 := by simp [w420111, h4]
        rw [this]
        simp [ht, Real.log_nonneg]
      · have : w420111 W = 1728 := by
          unfold w420111
          rw [div_eq_iff hΔ]
          linear_combination -(W.c_relation) + W.c₆ * w911673
        have h := w241174 (1728 : F)
        rw [this]
        rw [div_self (by norm_num)] at h
        simpa [ht] using h
    have hM : max (w072606 W) (ht (w420111 W) - log 1728) ≤ 5 * w372971 W + 12 * log 6 :=
      max_le hS (by linarith)
    have hc : 0 ≤ (1 - 5 * ε) / 6 := by linarith
    refine (mul_le_mul_of_nonneg_left hM hc).trans ?_
    nlinarith [mul_nonneg hε0.le hCf, mul_nonneg hε0.le (w667311.le.trans w599581),
      mul_nonneg hε0.le w667311.le]
  simp only [not_or] at w217862
  obtain ⟨h4, w911673⟩ := w217862
  have hx0 : w420111 W / 1728 ≠ 0 :=
    div_ne_zero (div_ne_zero (pow_ne_zero 3 h4) hΔ) (by norm_num)
  have w132172 : w420111 W / 1728 - 1 = W.c₆ ^ 2 / (1728 * W.Δ) := by
    unfold w420111
    field_simp
    linear_combination -W.c_relation
  have hx1 : w420111 W / 1728 ≠ 1 := by
    intro h
    rw [h, sub_self] at w132172
    exact div_ne_zero (pow_ne_zero 2 w911673) (mul_ne_zero (by norm_num) hΔ) w132172.symm
  have w496332 := w552858 F hd _ hx0 hx1
  obtain ⟨hD, hA, hB⟩ := w323015 F W hΔ h4 w911673
  obtain ⟨S, hS⟩ := w471238 W hΔ h4 w911673
  have conv : ∀ f : HeightOneSpectrum (𝓞 F) → ℝ, (∀ v ∉ S, f v = 0) →
      ∑ᶠ v, f v = ∑ v ∈ S, f v := fun f hf =>
    finsum_eq_sum_of_support_subset f fun v w573381 => by
      by_contra h
      exact w573381 (hf v h)
  have w245098 : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ w033364 v W ∧ 0 ≤ w932616 v W := by
    intro v
    obtain ⟨W₀, w783065, w159613⟩ : ∃ W', w116968 v W W' ∧ ¬ w601363 v W'.Δ (w029572 v W + 1) :=
      Nat.sInf_mem (w144128 v W hΔ)
    obtain ⟨-, -, -, ha0, w055743⟩ := w173766 v hΔ h4 w911673 w783065 w159613
    exact ⟨ha0, w055743⟩
  have hg : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ w291182 v W := by
    intro v
    have h1728 := (w040570 v).1
    have := w245098 v
    unfold w291182
    omega
  have hG : 0 ≤ (∑ᶠ v : HeightOneSpectrum (𝓞 F),
      (w291182 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F :=
    div_nonneg (finsum_nonneg fun v => mul_nonneg (by exact_mod_cast hg v) (hwt v)) w372449.le
  have hO : (∑ v ∈ S, (w698702 v (6 : F) : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ≤
      log 6 := by
    have h := w981585 (F := F) 6 (by norm_num) S
    push_cast at h
    rw [div_le_iff₀ w372449]
    linarith
  have key : ∀ v ∈ S, ((if v.valuation F (w420111 W / 1728) ≠ 1 ∨
        v.valuation F (w420111 W / 1728 - 1) ≠ 1 then log (Ideal.absNorm v.asIdeal : ℝ) else 0) +
        (w291182 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) ≤
      (w033364 v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
        (w932616 v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
        (v405730 v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
        4 * ((w698702 v (6 : F) : ℝ) * log (Ideal.absNorm v.asIdeal)) := by
    intro v _
    have hl := w274997 F v W hΔ h4 w911673
    have hw := hwt v
    split_ifs at hl ⊢
    · have h' : ((w291182 v W : ℤ) : ℝ) + 1 ≤ (w033364 v W : ℝ) + w932616 v W +
          (v405730 v W : ℝ) + 4 * (w698702 v (6 : F) : ℝ) := by exact_mod_cast hl
      nlinarith
    · have h' : ((w291182 v W : ℤ) : ℝ) ≤ (w033364 v W : ℝ) + w932616 v W +
          (v405730 v W : ℝ) + 4 * (w698702 v (6 : F) : ℝ) := by exact_mod_cast (by simpa using hl)
      nlinarith
  have hsum := Finset.sum_le_sum key
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have w790517 : w647290 (w420111 W / 1728) = (∑ v ∈ S, if v.valuation F (w420111 W / 1728) ≠ 1 ∨
      v.valuation F (w420111 W / 1728 - 1) ≠ 1 then log (Ideal.absNorm v.asIdeal : ℝ) else 0) /
      finrank ℚ F := by
    unfold w647290
    congr 1
    rw [conv]
    · exact Finset.sum_congr rfl fun v _ => finsum_eq_if
    · intro v w573381
      obtain ⟨-, -, -, -, -, -, h1, h2⟩ := hS v w573381
      rw [finsum_eq_if]
      simp [h1, h2]
  have w659517 := conv (fun v => (w291182 v W : ℝ) * log (Ideal.absNorm v.asIdeal))
    fun v w573381 => by simp [(hS v w573381).2.2.2.2.1]
  have eA := conv (fun v => (w033364 v W : ℝ) * log (Ideal.absNorm v.asIdeal))
    fun v w573381 => by simp [(hS v w573381).2.2.1]
  have eB := conv (fun v => (w932616 v W : ℝ) * log (Ideal.absNorm v.asIdeal))
    fun v w573381 => by simp [(hS v w573381).2.2.2.1]
  have w164545 := conv (fun v => (v405730 v W : ℝ) * log (Ideal.absNorm v.asIdeal))
    fun v w573381 => by simp [(hS v w573381).2.1]
  have hloc : w647290 (w420111 W / 1728) + (∑ᶠ v : HeightOneSpectrum (𝓞 F),
        (w291182 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ≤
      (∑ᶠ v : HeightOneSpectrum (𝓞 F), (w033364 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
          finrank ℚ F +
        (∑ᶠ v : HeightOneSpectrum (𝓞 F), (w932616 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
          finrank ℚ F + w372971 W +
        4 * ((∑ v ∈ S, (w698702 v (6 : F) : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F) := by
    rw [w790517, w659517, eA, eB, w372971, w164545, mul_div_assoc', ← add_div, ← add_div,
      ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right hsum w372449.le
  exact w756995 ε _ _ _ _ _ _ _ _ _ _ hε0 hε hG hO hloc hD hA hB w496332
    (w241174 _) w463900

end w387988
