module
public import P.M44073
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

public section

namespace w387988

open IsDedekindDomain NumberField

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

private lemma w040570 :
    0 ≤ w698702 v (1728 : F) ∧ w698702 v (1728 : F) ≤ 6 * w698702 v (6 : F) := by
  have w353514 := w092171 v 27 (by norm_num)
  have h1728 := w092171 v 1728 (by norm_num)
  have h : (1728 : F) * 27 = 6 ^ 6 := by norm_num
  have h' := congrArg (w698702 v) h
  rw [w241310 v (by norm_num) (by norm_num), w978745] at h'
  push_cast at w353514 h1728 h'
  constructor <;> omega

private lemma w144128 (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    ∃ n : ℕ, ∃ W', w116968 v W W' ∧ ¬ w601363 v W'.Δ (n + 1) := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
  have w452736 : π ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have w237831 : w698702 v π = 1 := by simp [w698702, hπ]
  set N : ℕ := (w698702 v W.a₁).natAbs + (w698702 v W.a₂).natAbs + (w698702 v W.a₃).natAbs +
    (w698702 v W.a₄).natAbs + (w698702 v W.a₆).natAbs with hN
  have hc : π ^ N ≠ 0 := pow_ne_zero _ w452736
  have key : ∀ (k : ℕ) (y : F), 1 ≤ k → -(N : ℤ) ≤ w698702 v y → w601363 v ((π ^ N) ^ k * y) 0 := by
    intro k y hk hy
    by_cases hy0 : y = 0
    · simp [w601363, hy0]
    rw [w075886 v (mul_ne_zero (pow_ne_zero _ hc) hy0), w241310 v (pow_ne_zero _ hc) hy0,
      w978745, w978745, w237831]
    have : (N : ℤ) ≤ (k : ℤ) * ((N : ℤ) * 1) := by nlinarith
    push_cast
    omega
  let C : WeierstrassCurve.VariableChange F := ⟨(Units.mk0 _ hc)⁻¹, 0, 0, 0⟩
  have w792005 : ((C.u⁻¹ : Fˣ) : F) = π ^ N := by simp [C]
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

theorem w143223 : w275090 := by
  intro w269974 F _ _ v W hΔ hc₄ w857313
  obtain ⟨W₀, w783065, w159613⟩ : ∃ W', w116968 v W W' ∧ ¬ w601363 v W'.Δ (w029572 v W + 1) :=
    Nat.sInf_mem (w144128 v W hΔ)
  obtain ⟨hshift, ha, hb, ha0, w055743⟩ := w173766 v hΔ hc₄ w857313 w783065 w159613
  have w911673 : (6 : F) ≠ 0 := by norm_num
  have w939991 : 0 ≤ w698702 v (6 : F) := by
    exact_mod_cast w092171 v 6 (by exact_mod_cast w911673)
  obtain ⟨w702372, w568345⟩ := w040570 v
  have w890153 : ∀ t : ℕ, 4 * (t : ℤ) ≤ w033364 v W → 6 * (t : ℤ) ≤ w932616 v W →
      (t : ℤ) ≤ w698702 v (6 : F) := by
    intro t h₄ h₆
    have := w269974 F v W W₀ hΔ w783065 w159613 t (w931852 v _ fun _ => by push_cast; omega)
      (w931852 v _ fun _ => by push_cast; omega)
    exact (w075886 v w911673 t).1 this
  have hf : (w029572 v W = 0 ∧ v405730 v W = 0) ∨ (v405730 v W = 1 ∧ w033364 v W = 0) ∨
      v405730 v W = 2 := by
    unfold v405730
    split_ifs with h0 h1
    · exact Or.inl ⟨h0, rfl⟩
    · obtain ⟨W₁, hW₁, hm₁, hc⟩ := h1
      obtain ⟨-, ha₁, -, w409747, -⟩ := w173766 v hΔ hc₄ w857313 hW₁ hm₁
      have w727397 : W₁.c₄ ≠ 0 := fun h => by simp [h, w601363] at hc
      rw [w075886 v w727397] at hc
      push_cast at hc
      exact Or.inr (Or.inl ⟨rfl, by omega⟩)
    · exact Or.inr (Or.inr rfl)
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hx : w420111 W / 1728 = W.c₄ ^ 3 * W.Δ⁻¹ * (1728 : F)⁻¹ := by
    rw [w420111]
    ring
  have hx1 : w420111 W / 1728 - 1 = W.c₆ ^ 2 * W.Δ⁻¹ * (1728 : F)⁻¹ := by
    rw [w420111]
    field_simp
    linear_combination -W.c_relation
  have w288221 : w420111 W / 1728 ≠ 0 := by
    rw [hx]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc₄) (inv_ne_zero hΔ)) (inv_ne_zero h1728)
  have w400817 : w420111 W / 1728 - 1 ≠ 0 := by
    rw [hx1]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ w857313) (inv_ne_zero hΔ)) (inv_ne_zero h1728)
  have w148394 : w698702 v (w420111 W / 1728) = 3 * w698702 v W.c₄ - w698702 v W.Δ - w698702 v (1728 : F) := by
    rw [hx, w241310 v (mul_ne_zero (pow_ne_zero _ hc₄) (inv_ne_zero hΔ)) (inv_ne_zero h1728),
      w241310 v (pow_ne_zero _ hc₄) (inv_ne_zero hΔ), w978745, w747972, w747972]
    push_cast
    ring
  have w120093 : w698702 v (w420111 W / 1728 - 1) =
      2 * w698702 v W.c₆ - w698702 v W.Δ - w698702 v (1728 : F) := by
    rw [hx1, w241310 v (mul_ne_zero (pow_ne_zero _ w857313) (inv_ne_zero hΔ)) (inv_ne_zero h1728),
      w241310 v (pow_ne_zero _ w857313) (inv_ne_zero hΔ), w978745, w747972, w747972]
    push_cast
    ring
  obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le
    (show 0 ≤ min (w033364 v W / 4) (w932616 v W / 6) by omega)
  have w669565 := w890153 t (by omega) (by omega)
  unfold w291182
  simp only [w033364, w932616] at ha0 w055743 ht hf ⊢
  split_ifs with w500537
  · rw [ne_eq, ne_eq, v491841 v w288221, v491841 v w400817, w148394,
      w120093] at w500537
    omega
  · rw [not_or, not_not, not_not, v491841 v w288221, v491841 v w400817, w148394,
      w120093] at w500537
    omega

end w387988
