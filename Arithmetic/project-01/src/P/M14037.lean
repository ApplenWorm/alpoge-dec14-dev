module
public import P.M44073
import P.M97056
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

public section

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

private lemma w747972 (x : F) : w698702 v x⁻¹ = -w698702 v x := by
  simp only [w698702, map_inv₀, WithZero.log_inv]

private lemma v491841 {x : F} (hx : x ≠ 0) :
    v.valuation F x = 1 ↔ w698702 v x = 0 := by
  rw [w094742 v hx, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero]

private lemma w931852 {x : F} (n : ℕ) (h : x ≠ 0 → (n : ℤ) ≤ w698702 v x) : w601363 v x n := by
  by_cases hx : x = 0
  · simp [w601363, hx]
  · exact (w075886 v hx n).2 (h hx)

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
    (w698702 v W.a₄).natAbs + (w698702 v W.a₆).natAbs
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
    · simpa [WeierstrassCurve.variableChange_a₁, w792005, C] using key 1 W.a₁ le_rfl (by omega)
    · simpa [WeierstrassCurve.variableChange_a₂, w792005, C] using key 2 W.a₂ (by norm_num) (by omega)
    · simpa [WeierstrassCurve.variableChange_a₃, w792005, C] using key 3 W.a₃ (by norm_num) (by omega)
    · simpa [WeierstrassCurve.variableChange_a₄, w792005, C] using key 4 W.a₄ (by norm_num) (by omega)
    · simpa [WeierstrassCurve.variableChange_a₆, w792005, C] using key 6 W.a₆ (by norm_num) (by omega)
  · have w870431 : (C • W).Δ ≠ 0 := by
      rw [WeierstrassCurve.variableChange_Δ]
      exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hΔ
    rw [w075886 v w870431]
    omega

private lemma w173766 {W W' : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (w857313 : W.c₆ ≠ 0) (hW' : w116968 v W W') (w159613 : ¬ w601363 v W'.Δ (w029572 v W + 1)) :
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
  exact ⟨by omega, by omega⟩

private lemma w754844 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (w857313 : W.c₆ ≠ 0) : 0 ≤ w291182 v W := by
  obtain ⟨W₀, w783065, w159613⟩ : ∃ W', w116968 v W W' ∧ ¬ w601363 v W'.Δ (w029572 v W + 1) :=
    Nat.sInf_mem (w144128 v W hΔ)
  obtain ⟨ha0, w055743⟩ := w173766 v hΔ hc₄ w857313 w783065 w159613
  obtain ⟨w702372, -⟩ := w040570 v
  unfold w291182
  omega

private lemma w670500 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) :
    w420111 W / 1728 = W.c₄ ^ 3 * W.Δ⁻¹ * (1728 : F)⁻¹ ∧
      w420111 W / 1728 - 1 = W.c₆ ^ 2 * W.Δ⁻¹ * (1728 : F)⁻¹ := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  refine ⟨by rw [w420111]; ring, ?_⟩
  rw [w420111]
  field_simp
  linear_combination -W.c_relation

private lemma w403573 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (w857313 : W.c₆ ≠ 0) : w420111 W / 1728 ≠ 0 ∧ w420111 W / 1728 - 1 ≠ 0 := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  obtain ⟨hx, hx1⟩ := w670500 hΔ
  refine ⟨?_, ?_⟩
  · rw [hx]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc₄) (inv_ne_zero hΔ)) (inv_ne_zero h1728)
  · rw [hx1]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ w857313) (inv_ne_zero hΔ)) (inv_ne_zero h1728)

private lemma w037502 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (w857313 : W.c₆ ≠ 0) :
    w698702 v (w420111 W / 1728) = 3 * w698702 v W.c₄ - w698702 v W.Δ - w698702 v (1728 : F) ∧
      w698702 v (w420111 W / 1728 - 1) = 2 * w698702 v W.c₆ - w698702 v W.Δ - w698702 v (1728 : F) := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  obtain ⟨hx, hx1⟩ := w670500 hΔ
  refine ⟨?_, ?_⟩
  · rw [hx, w241310 v (mul_ne_zero (pow_ne_zero _ hc₄) (inv_ne_zero hΔ)) (inv_ne_zero h1728),
      w241310 v (pow_ne_zero _ hc₄) (inv_ne_zero hΔ), w978745, w747972, w747972]
    push_cast
    ring
  · rw [hx1, w241310 v (mul_ne_zero (pow_ne_zero _ w857313) (inv_ne_zero hΔ)) (inv_ne_zero h1728),
      w241310 v (pow_ne_zero _ w857313) (inv_ne_zero hΔ), w978745, w747972, w747972]
    push_cast
    ring

private lemma w976188 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (w857313 : W.c₆ ≠ 0)
    (w573381 : ∀ x ∈ [W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, W.c₄, W.c₆, W.Δ, (6 : F)], x ≠ 0 → w698702 v x = 0) :
    w029572 v W = 0 ∧ v405730 v W = 0 ∧ w033364 v W = 0 ∧ w932616 v W = 0 ∧
      w291182 v W = 0 ∧ w698702 v (6 : F) = 0 ∧ v.valuation F (w420111 W / 1728) = 1 ∧
      v.valuation F (w420111 W / 1728 - 1) = 1 := by
  have hint : ∀ x ∈ [W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, W.c₄, W.c₆, W.Δ, (6 : F)], w601363 v x 0 :=
    fun x hx => w931852 v 0 fun h0 => by rw [w573381 x hx h0]; simp
  have hW : w116968 v W W :=
    ⟨⟨1, (one_smul _ _).symm⟩, hint _ (by simp), hint _ (by simp), hint _ (by simp),
      hint _ (by simp), hint _ (by simp)⟩
  have w546415 := w573381 _ (by simp) hΔ
  have w665457 := w573381 _ (by simp) hc₄
  have w217643 := w573381 _ (by simp) w857313
  have w939991 := w573381 _ (by simp) (by norm_num : (6 : F) ≠ 0)
  have w159613 : w029572 v W = 0 := by
    refine Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨W, hW, ?_⟩)
    rw [w075886 v hΔ, w546415]
    norm_num
  obtain ⟨w702372, w568345⟩ := w040570 v
  have hs : w914237 v W = 0 := by simp [w914237, w546415, w159613]
  obtain ⟨hx0, w709511⟩ := w403573 hΔ hc₄ w857313
  obtain ⟨w148394, w120093⟩ := w037502 v hΔ hc₄ w857313
  refine ⟨w159613, by simp [v405730, w159613], by simp [w033364, w665457, hs],
    by simp [w932616, w217643, hs], ?_, w939991, ?_, ?_⟩
  · simp only [w291182, w033364, w932616, w665457, w217643, hs, w159613]
    omega
  · rw [v491841 v hx0, w148394]
    omega
  · rw [v491841 v w709511, w120093]
    omega

end Local

section Sums

variable {F : Type} [Field F] [NumberField F]

private lemma v083101 {x : WithZero (Multiplicative ℤ)} (hx : x ≠ 0) :
    (WithZero.unzero hx).toAdd = WithZero.log x := by
  cases x with
  | zero => exact absurd rfl hx
  | coe a => rfl

private lemma w734433 (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    log ‖FinitePlace.embedding v x‖ = -((w698702 v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) := by
  have w573381 : v.valuation F x ≠ 0 := (v.valuation F).ne_zero_iff.mpr hx
  rw [FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ w573381, NNReal.coe_zpow,
    Real.log_zpow, v083101 w573381, w698702]
  push_cast
  ring

private lemma w178118 {x : F} (hx : x ≠ 0) :
    (Function.mulSupport fun v : HeightOneSpectrum (𝓞 F) => ‖FinitePlace.embedding v x‖).Finite ∧
      ∏ᶠ v : HeightOneSpectrum (𝓞 F), ‖FinitePlace.embedding v x‖ =
        |(Algebra.norm ℚ x : ℝ)|⁻¹ := by
  have key : (fun v : HeightOneSpectrum (𝓞 F) => ‖FinitePlace.embedding v x‖) =
      (fun w : FinitePlace F => w x) ∘ FinitePlace.equivHeightOneSpectrum.symm := by
    funext v
    exact (FinitePlace.equivHeightOneSpectrum_symm_apply v x).symm
  refine ⟨?_, ?_⟩
  · rw [key, Function.mulSupport_comp_eq_preimage]
    exact (FinitePlace.hasFiniteMulSupport hx).preimage
      FinitePlace.equivHeightOneSpectrum.symm.injective.injOn
  · have h := finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
      (f := fun w : FinitePlace F => w x)
    rw [FinitePlace.prod_eq_inv_abs_norm hx] at h
    push_cast at h
    rw [← h]
    exact congrArg (fun f => ∏ᶠ v, f v) key

private lemma w537025 {x : F} (hx : x ≠ 0) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) =>
        (w698702 v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)).Finite ∧
      ∑ᶠ v : HeightOneSpectrum (𝓞 F), (w698702 v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) =
        log |(Algebra.norm ℚ x : ℝ)| := by
  obtain ⟨hfin, w728137⟩ := w178118 hx
  have w990265 : (fun v : HeightOneSpectrum (𝓞 F) =>
      (w698702 v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) =
      fun v => -log ‖FinitePlace.embedding v x‖ := by
    funext v
    rw [w734433 v hx, neg_neg]
  rw [w990265]
  refine ⟨hfin.subset fun v w573381 => ?_, ?_⟩
  · intro h1
    apply w573381
    simp [show ‖FinitePlace.embedding v x‖ = 1 from h1]
  · rw [finsum_neg_distrib,
      ← Real.log_finprod fun v => norm_pos_iff.mpr ((map_ne_zero _).mpr hx), w728137, Real.log_inv,
      neg_neg]

private lemma w089231 (n : ℕ) (hn : n ≠ 0) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) =>
        (w698702 v (n : F) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)).Finite ∧
      ∑ᶠ v : HeightOneSpectrum (𝓞 F), (w698702 v (n : F) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) =
        finrank ℚ F * log n := by
  have hx : (n : F) ≠ 0 := by exact_mod_cast hn
  obtain ⟨h1, h2⟩ := w537025 hx
  refine ⟨h1, ?_⟩
  rw [h2]
  have hN : Algebra.norm ℚ (n : F) = (n : ℚ) ^ finrank ℚ F := by
    rw [← map_natCast (algebraMap ℚ F), Algebra.norm_algebraMap]
  rw [hN]
  push_cast
  rw [abs_pow, abs_of_nonneg (Nat.cast_nonneg _), Real.log_pow]

private lemma w109389 (x : F) :
    {v : HeightOneSpectrum (𝓞 F) | x ≠ 0 ∧ w698702 v x ≠ 0}.Finite := by
  by_cases hx : x = 0
  · simp [hx]
  · refine (w537025 hx).1.subset fun v w573381 => ?_
    simp only [Function.mem_support]
    exact mul_ne_zero (by exact_mod_cast w573381.2)
      (Real.log_pos (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)).ne'

private lemma w523526 (l : List F) :
    {v : HeightOneSpectrum (𝓞 F) | ∃ x ∈ l, x ≠ 0 ∧ w698702 v x ≠ 0}.Finite := by
  refine ((List.finite_toSet l).biUnion fun x _ => w109389 x).subset ?_
  rintro v ⟨x, hx, h⟩
  exact Set.mem_biUnion hx h

omit [NumberField F] in
private lemma w442207 {f : HeightOneSpectrum (𝓞 F) → ℝ}
    (S : Finset (HeightOneSpectrum (𝓞 F))) (h : ∀ v ∉ S, f v = 0) :
    ∑ᶠ v, f v = ∑ v ∈ S, f v :=
  finsum_eq_sum_of_support_subset f fun v w573381 => by
    by_contra hS
    exact w573381 (h v hS)

open scoped Classical in
private lemma w356011 (x : F) :
    w647290 x * finrank ℚ F = ∑ᶠ v : HeightOneSpectrum (𝓞 F),
      (if v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1 then
        log (Ideal.absNorm v.asIdeal : ℝ) else 0) := by
  have hd : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  rw [w647290, div_mul_cancel₀ _ hd]
  congr 1
  funext v
  exact finsum_eq_if

private lemma w398625 : w647290 (-1 : F) ≤ log 2 := by
  classical
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  obtain ⟨hfin, hsum⟩ := w089231 (F := F) 2 (by norm_num)
  simp only [Nat.cast_ofNat] at hfin hsum
  have h2 : (2 : F) ≠ 0 := by norm_num
  have w167635 : ∀ v : HeightOneSpectrum (𝓞 F),
      (if v.valuation F (-1 : F) ≠ 1 ∨ v.valuation F (-1 - 1 : F) ≠ 1 then
        log (Ideal.absNorm v.asIdeal : ℝ) else 0) ≤
        (w698702 v (2 : F) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) ∧
      ((if v.valuation F (-1 : F) ≠ 1 ∨ v.valuation F (-1 - 1 : F) ≠ 1 then
        log (Ideal.absNorm v.asIdeal : ℝ) else 0) ≠ 0 →
        (w698702 v (2 : F) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) ≠ 0) := by
    intro v
    have hL : 0 < log (Ideal.absNorm v.asIdeal : ℝ) :=
      Real.log_pos (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)
    have w538570 := w092171 v 2 (by norm_num)
    simp only [Nat.cast_ofNat] at w538570
    have hm : (-1 - 1 : F) = -2 := by norm_num
    have hiff : (v.valuation F (-1 : F) ≠ 1 ∨ v.valuation F (-1 - 1 : F) ≠ 1) ↔
        w698702 v (2 : F) ≠ 0 := by
      rw [hm, Valuation.map_neg, Valuation.map_neg, map_one]
      simp only [ne_eq, not_true_eq_false, false_or, v491841 v h2]
    simp only [hiff]
    split_ifs with hc
    · have : (1 : ℝ) ≤ w698702 v (2 : F) := by exact_mod_cast (by omega : (1 : ℤ) ≤ _)
      exact ⟨by nlinarith, fun _ => mul_ne_zero (by positivity) hL.ne'⟩
    · exact ⟨mul_nonneg (by exact_mod_cast w538570) hL.le, fun h => absurd rfl h⟩
  have hle := finsum_le_finsum (hfin.subset fun v w573381 => (w167635 v).2 w573381) hfin fun v => (w167635 v).1
  rw [hsum, ← w356011] at hle
  rw [mul_comm (finrank ℚ F : ℝ)] at hle
  exact le_of_mul_le_mul_right hle hd

private lemma w920922 (w274997 : w917284) (W : WeierstrassCurve F)
    (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0) (w857313 : W.c₆ ≠ 0) :
    w647290 (w420111 W / 1728) + (∑ᶠ v : HeightOneSpectrum (𝓞 F),
        (w291182 v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F ≤
      (∑ᶠ v : HeightOneSpectrum (𝓞 F), (w033364 v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) /
          finrank ℚ F +
        (∑ᶠ v : HeightOneSpectrum (𝓞 F), (w932616 v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) /
          finrank ℚ F +
        w372971 W + 4 * log 6 := by
  classical
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  set S := (w523526
    [W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, W.c₄, W.c₆, W.Δ, (6 : F)]).toFinset with hS
  have hout : ∀ v ∉ S, ∀ x ∈ [W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, W.c₄, W.c₆, W.Δ, (6 : F)],
      x ≠ 0 → w698702 v x = 0 := by
    intro v w573381 x hx h0
    rw [hS, Set.Finite.mem_toFinset] at w573381
    by_contra h
    exact w573381 ⟨x, hx, h0, h⟩
  have z := fun v w573381 => w976188 v hΔ hc₄ w857313 (hout v w573381)
  have w727708 : ((6 : ℕ) : F) = 6 := by norm_num
  have w215507 := (w089231 (F := F) 6 (by norm_num)).2
  rw [w727708] at w215507
  rw [w442207 S fun v w573381 => by simp [(z v w573381).2.2.2.2.2.1]] at w215507
  have w986635 := w356011 (w420111 W / 1728)
  rw [w442207 S fun v w573381 => by simp [(z v w573381).2.2.2.2.2.2]] at w986635
  rw [w442207 S fun v w573381 => by simp [(z v w573381).2.2.2.2.1],
    w442207 S fun v w573381 => by simp [(z v w573381).2.2.1],
    w442207 S fun v w573381 => by simp [(z v w573381).2.2.2.1], w372971,
    w442207 S fun v w573381 => by simp [(z v w573381).2.1]]
  have w167635 : ∀ v ∈ S,
      (if v.valuation F (w420111 W / 1728) ≠ 1 ∨ v.valuation F (w420111 W / 1728 - 1) ≠ 1 then
        log (Ideal.absNorm v.asIdeal : ℝ) else 0) +
        (w291182 v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) ≤
      (w033364 v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) +
        (w932616 v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) +
        (v405730 v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) +
        4 * ((w698702 v (6 : F) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) := by
    intro v _
    have hL : 0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) := Real.log_natCast_nonneg _
    have h := w274997 F v W hΔ hc₄ w857313
    split_ifs at h ⊢ with hc
    · have h' : (w291182 v W : ℝ) + 1 ≤
          w033364 v W + w932616 v W + (v405730 v W : ℝ) + 4 * w698702 v (6 : F) := by
        exact_mod_cast h
      nlinarith
    · have h' : (w291182 v W : ℝ) + 0 ≤
          w033364 v W + w932616 v W + (v405730 v W : ℝ) + 4 * w698702 v (6 : F) := by
        exact_mod_cast h
      nlinarith
  have hsum := Finset.sum_le_sum w167635
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [← w986635, w215507] at hsum
  refine le_of_mul_le_mul_right ?_ hd
  simp only [add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

private lemma w551391 (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (w857313 : W.c₆ ≠ 0) :
    0 ≤ (∑ᶠ v : HeightOneSpectrum (𝓞 F),
        (w291182 v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F :=
  div_nonneg (finsum_nonneg fun v => mul_nonneg (by exact_mod_cast w754844 v hΔ hc₄ w857313)
    (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)

end Sums

section w075803

variable {F : Type} [Field F] [NumberField F]

private lemma w613216 : ht (1728 : F) ≤ log 1728 := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := w439130.V.v756704.w556068 F 1728 (by norm_num)
  push_cast at h
  rw [ht, div_le_iff₀ hd]
  linarith

private lemma w614190 (W : WeierstrassCurve F) :
    ht (w420111 W) - log 1728 ≤ ht (w420111 W / 1728) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hj : w420111 W = w420111 W / 1728 * 1728 := (div_mul_cancel₀ _ (by norm_num)).symm
  have h := Height.logHeight₁_mul_le (w420111 W / 1728) (1728 : F)
  rw [← hj] at h
  have h1728 := w613216 (F := F)
  simp only [ht] at h1728 ⊢
  rw [div_le_iff₀ hd] at h1728
  rw [sub_le_iff_le_add, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

end w075803

private lemma w862894 : log 2 + 8 * log 6 ≤ 16 := by
  have h : log 2 + 8 * log 6 = log (2 * 6 ^ 8) := by
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    ring
  rw [h, Real.log_le_iff_le_exp (by norm_num)]
  have he : (2.7 : ℝ) ≤ exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have hp : (2.7 : ℝ) ^ 16 ≤ exp 1 ^ 16 := pow_le_pow_left₀ (by norm_num) he 16
  rw [← Real.exp_nat_mul] at hp
  norm_num at hp ⊢
  linarith

theorem w075873 : w782516 := by
  intro d ε C hε w992630 w552858 w274997 w323015 w159584 F _ _ hd W hΔ
  have hT : 0 ≤ w372971 W :=
    div_nonneg (finsum_nonneg fun v => mul_nonneg (Nat.cast_nonneg _)
      (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)
  have w599581 := w862894
  have w667311 : 0 < log 2 := Real.log_pos one_lt_two
  have w437485 : log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
    linarith
  have w924104 : 0 ≤ log 6 := Real.log_nonneg (by norm_num)
  have w243573 : (0 : ℝ) ≤ 1 + ε := by linarith
  have w053198 : (0 : ℝ) ≤ (1 - 5 * ε) / 6 := by linarith
  have hC : 0 ≤ (1 + ε) * (log 2 + log |(discr F : ℝ)| / d) + C := by
    have h := w552858 F hd (-1) (by norm_num) (by norm_num)
    rw [show ht (-1 : F) = 0 by simp [ht, Height.logHeight₁_neg, Height.logHeight₁_one]] at h
    have hn := w398625 (F := F)
    nlinarith [mul_le_mul_of_nonneg_left hn w243573]
  by_cases w217862 : W.c₄ = 0 ∨ W.c₆ = 0
  · have hS := w159584 F W hΔ w217862
    have hj : ht (w420111 W) - log 1728 ≤ 0 := by
      rcases w217862 with h4 | w911673
      · have : w420111 W = 0 := by simp [w420111, h4]
        rw [this, ht, Height.logHeight₁_zero, zero_div]
        linarith [Real.log_nonneg   (by norm_num : (1 : ℝ) ≤ 1728)]
      · have : w420111 W = 1728 := by
          rw [w420111, div_eq_iff hΔ]
          linear_combination -W.c_relation + (W.c₆ + 0) * w911673 + 0 * w911673
        rw [this]
        linarith [w613216 (F := F)]
    have hmax : max (w072606 W) (ht (w420111 W) - log 1728) ≤ 5 * w372971 W + 12 * log 6 :=
      max_le hS (by linarith)
    have h1 := mul_le_mul_of_nonneg_left hmax w053198
    nlinarith [mul_nonneg hε.le hT, mul_nonneg hε.le w924104, mul_nonneg hε.le w667311.le]
  · obtain ⟨hc₄, w857313⟩ := not_or.mp w217862
    obtain ⟨hx0, w709511⟩ := w403573 hΔ hc₄ w857313
    have hA := w552858 F hd (w420111 W / 1728) hx0 (sub_ne_zero.mp w709511)
    obtain ⟨w081952, hZ2, w934531⟩ := w323015 F W hΔ hc₄ w857313
    have hS := w920922 w274997 W hΔ hc₄ w857313
    have hG := w551391 W hΔ hc₄ w857313
    have hj := w614190 W
    set G := (∑ᶠ v : HeightOneSpectrum (𝓞 F),
      (w291182 v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F
    set A := (∑ᶠ v : HeightOneSpectrum (𝓞 F),
      (w033364 v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F
    set B := (∑ᶠ v : HeightOneSpectrum (𝓞 F),
      (w932616 v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F
    set H := ht (w420111 W / 1728) + G
    have h1 : H ≤ (1 + ε) * (A + B + w372971 W + 4 * log 6 + log |(discr F : ℝ)| / d) + C := by
      nlinarith [mul_nonneg hε.le hG, mul_le_mul_of_nonneg_left hS w243573]
    have hAB : A + B ≤ 5 * H / 6 + log 2 / 2 := by linarith
    have h2 : (1 - 5 * ε) / 6 * H ≤
        (1 + ε) * (w372971 W + log 2 / 2 + 4 * log 6 + log |(discr F : ℝ)| / d) + C := by
      nlinarith [mul_le_mul_of_nonneg_left hAB w243573]
    have hmax : max (w072606 W) (ht (w420111 W) - log 1728) ≤ H := max_le w081952 (by linarith)
    have hk : log 2 / 2 + 4 * log 6 ≤ 8 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hmax w053198, mul_le_mul_of_nonneg_left hk w243573]

end w387988
