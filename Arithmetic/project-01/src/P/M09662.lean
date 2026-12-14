module
public import P.M22568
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
  have h1728 := w092171 v 1728 (by norm_num)
  push_cast at h1728
  unfold w291182
  omega

private lemma w150285 {W : WeierstrassCurve F} (hint : w737083 v W)
    (hΔ : v.valuation F W.Δ = 1) (h₄ : v.valuation F W.c₄ = 1) (h₆ : v.valuation F W.c₆ = 1)
    (h1728 : v.valuation F (1728 : F) = 1) :
    v405730 v W = 0 ∧ w033364 v W = 0 ∧ w932616 v W = 0 ∧ w291182 v W = 0 := by
  have ho : ∀ y : F, v.valuation F y = 1 → w698702 v y = 0 := fun y h => by simp [w698702, h]
  have hn : w029572 v W = 0 := by
    unfold w029572
    refine Nat.sInf_eq_zero.2 (Or.inl ⟨W, ⟨⟨1, (one_smul _ W).symm⟩, hint⟩, ?_⟩)
    rw [w601363, hΔ, ← WithZero.exp_zero, WithZero.exp_le_exp]
    norm_num
  have hs : w914237 v W = 0 := by simp [w914237, ho _ hΔ, hn]
  refine ⟨by simp [v405730, hn], ?_, ?_, ?_⟩
  · simp [w033364, hs, ho _ h₄]
  · simp [w932616, hs, ho _ h₆]
  · simp [w291182, w033364, w932616, hs, ho _ h₄, ho _ h₆, ho _ h1728, hn]

end Local

variable {F : Type} [Field F] [NumberField F]

private lemma w907638 {y : F} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y ≠ 1}.Finite := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) y
  have w055743 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at hy
  have hfin : ∀ c : 𝓞 F, c ≠ 0 → {v : HeightOneSpectrum (𝓞 F) | c ∈ v.asIdeal}.Finite :=
    fun c hc => (Ideal.finite_factors (I := Ideal.span {c}) (by simpa using hc)).subset
      fun v w573381 => Ideal.dvd_span_singleton.2 w573381
  have w313712 : ∀ (v : HeightOneSpectrum (𝓞 F)) (c : 𝓞 F), c ∉ v.asIdeal →
      v.valuation F (algebraMap (𝓞 F) F c) = 1 := fun v c hc =>
    le_antisymm (v.valuation_le_one c) (not_lt.1 fun h => hc ((v.valuation_lt_one_iff_mem c).1 h))
  refine ((hfin a ha0).union (hfin b w055743)).subset fun v w573381 => ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at h
  exact w573381 (by rw [map_div₀, w313712 v a h.1, w313712 v b h.2, div_one])

private lemma w527445 (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT : ∀ v ∉ T, v.valuation F (6 : F) = 1) :
    ∑ v ∈ T, (w698702 v (6 : F) : ℝ) * log (Ideal.absNorm v.asIdeal) = finrank ℚ F * log 6 := by
  have w911673 : (6 : F) ≠ 0 := by norm_num
  have hpos : ∀ v : HeightOneSpectrum (𝓞 F), (0 : ℝ) < Ideal.absNorm v.asIdeal := fun v =>
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot))
  have hnorm : ∀ v : HeightOneSpectrum (𝓞 F), ‖FinitePlace.embedding v (6 : F)‖ =
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-w698702 v (6 : F)) := by
    intro v
    rw [FinitePlace.norm_embedding', w094742 v w911673,
      WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
    have key : ∀ (k : ℤ) (h : WithZero.exp k ≠ 0), Multiplicative.toAdd (WithZero.unzero h) = k :=
      fun k h => rfl
    simp [key]
  have hp := FinitePlace.prod_eq_inv_abs_norm w911673
  simp only [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm,
    FinitePlace.equivHeightOneSpectrum_symm_apply] at hp
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := T) fun v w573381 => by
      by_contra h
      exact (Function.mem_mulSupport.1 w573381) (by rw [hnorm]; simp [w698702, hT v h])] at hp
  have hn : Algebra.norm ℚ (6 : F) = 6 ^ finrank ℚ F := by
    rw [show (6 : F) = algebraMap ℚ F 6 by simp, Algebra.norm_algebraMap]
  rw [hn] at hp
  have w463900 := congrArg Real.log hp
  rw [Real.log_prod fun v _ => by rw [hnorm]; exact (zpow_pos (hpos v) _).ne'] at w463900
  simp only [hnorm, Real.log_zpow] at w463900
  push_cast at w463900
  rw [abs_of_nonneg (by positivity), Real.log_inv, Real.log_pow] at w463900
  have e : ∑ v ∈ T, (w698702 v (6 : F) : ℝ) * log (Ideal.absNorm v.asIdeal) =
      -∑ v ∈ T, (-(w698702 v (6 : F) : ℝ)) * log (Ideal.absNorm v.asIdeal) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e, w463900]
  ring

private lemma w188523 (hloc : w917284) {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0)
    (hc₄ : W.c₄ ≠ 0) (w857313 : W.c₆ ≠ 0) :
    (∑ᶠ v : HeightOneSpectrum (𝓞 F), (w291182 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F + w647290 (w420111 W / 1728) ≤
      (∑ᶠ v : HeightOneSpectrum (𝓞 F), (w033364 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F +
      (∑ᶠ v : HeightOneSpectrum (𝓞 F), (w932616 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F + w372971 W + 4 * log 6 := by
  classical
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hx0 : w420111 W / 1728 ≠ 0 :=
    div_ne_zero (div_ne_zero (pow_ne_zero _ hc₄) hΔ) h1728
  have hx1 : w420111 W / 1728 - 1 = W.c₆ ^ 2 / (1728 * W.Δ) := by
    rw [w420111]
    field_simp
    linear_combination (-1 : F) * W.c_relation
  have w709511 : w420111 W / 1728 - 1 ≠ 0 := by
    rw [hx1]
    exact div_ne_zero (pow_ne_zero _ w857313) (mul_ne_zero h1728 hΔ)
  set x := w420111 W / 1728 with hx
  let L : List F := [W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, W.Δ, W.c₄, W.c₆, 6, 1728, x, x - 1]
  have hS : (⋃ y ∈ {y | y ∈ L},
      {v : HeightOneSpectrum (𝓞 F) | y ≠ 0 ∧ v.valuation F y ≠ 1}).Finite :=
    Set.Finite.biUnion (List.finite_toSet L) fun y _ => by
      by_cases hy : y = 0
      · simp [hy]
      · exact (w907638 hy).subset fun v w573381 => w573381.2
  set T := hS.toFinset
  have good : ∀ v ∉ T, ∀ y ∈ L, y ≠ 0 → v.valuation F y = 1 := by
    intro v w573381 y hy hy0
    by_contra h
    exact w573381 (hS.mem_toFinset.2 (Set.mem_biUnion hy ⟨hy0, h⟩))
  have hint : ∀ v ∉ T, w737083 v W := by
    intro v w573381
    have hd : ∀ y ∈ L, w601363 v y 0 := by
      intro y hy
      by_cases hy0 : y = 0
      · simp [w601363, hy0]
      · simp [w601363, good v w573381 y hy hy0]
    exact ⟨hd _ (by simp [L]), hd _ (by simp [L]), hd _ (by simp [L]), hd _ (by simp [L]),
      hd _ (by simp [L])⟩
  have w579418 : ∀ v ∉ T, v405730 v W = 0 ∧ w033364 v W = 0 ∧ w932616 v W = 0 ∧
      w291182 v W = 0 := fun v w573381 =>
    w150285 v (hint v w573381) (good v w573381 _ (by simp [L]) hΔ) (good v w573381 _ (by simp [L]) hc₄)
      (good v w573381 _ (by simp [L]) w857313) (good v w573381 _ (by simp [L]) h1728)
  have w708934 : ∀ v ∉ T, v.valuation F (6 : F) = 1 := fun v w573381 =>
    good v w573381 _ (by simp [L]) (by norm_num)
  have w373821 : ∀ v ∉ T, ¬ (v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) := fun v w573381 => by
    rw [not_or, not_not, not_not]
    exact ⟨good v w573381 _ (by simp [L]) hx0, good v w573381 _ (by simp [L]) w709511⟩
  have hsupp : ∀ φ : HeightOneSpectrum (𝓞 F) → ℝ, (∀ v ∉ T, φ v = 0) →
      ∑ᶠ v, φ v * log (Ideal.absNorm v.asIdeal) = ∑ v ∈ T, φ v * log (Ideal.absNorm v.asIdeal) := by
    intro φ hφ
    refine finsum_eq_sum_of_support_subset _ fun v w573381 => ?_
    by_contra h
    exact (Function.mem_support.1 w573381) (by simp [hφ v h])
  have w659517 := hsupp (fun v => (w291182 v W : ℝ)) fun v w573381 => by simp [(w579418 v w573381).2.2.2]
  have eA := hsupp (fun v => (w033364 v W : ℝ)) fun v w573381 => by simp [(w579418 v w573381).2.1]
  have eB := hsupp (fun v => (w932616 v W : ℝ)) fun v w573381 => by simp [(w579418 v w573381).2.2.1]
  have w772004 := hsupp (fun v => (v405730 v W : ℝ)) fun v w573381 => by simp [(w579418 v w573381).1]
  have w240417 : w647290 x = (∑ v ∈ T, if (v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) then
      log (Ideal.absNorm v.asIdeal : ℝ) else 0) / finrank ℚ F := by
    rw [w647290]
    congr 1
    rw [finsum_congr fun v => finsum_eq_if]
    refine finsum_eq_sum_of_support_subset _ fun v w573381 => ?_
    by_contra h
    exact (Function.mem_support.1 w573381) (ite_eq_right (w373821 v h))
  rw [w659517, eA, eB, w240417, w372971, w772004]
  have w167635 : ∀ v ∈ T, (w291182 v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
      (if (v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) then
        log (Ideal.absNorm v.asIdeal : ℝ) else 0) ≤
      (w033364 v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
        (w932616 v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
        (v405730 v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
        4 * ((w698702 v (6 : F) : ℝ) * log (Ideal.absNorm v.asIdeal)) := by
    intro v _
    have h := hloc F v W hΔ hc₄ w857313
    rw [← hx] at h
    have hw : 0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) := Real.log_natCast_nonneg _
    split_ifs at h ⊢
    · have h' : (w291182 v W : ℝ) + 1 ≤
          (w033364 v W : ℝ) + w932616 v W + v405730 v W + 4 * w698702 v (6 : F) := by
        exact_mod_cast h
      nlinarith
    · have h' : (w291182 v W : ℝ) + 0 ≤
          (w033364 v W : ℝ) + w932616 v W + v405730 v W + 4 * w698702 v (6 : F) := by
        exact_mod_cast h
      nlinarith
  have hsum := Finset.sum_le_sum w167635
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [w527445 T w708934] at hsum
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have h4 : 4 * log 6 = 4 * ((finrank ℚ F : ℝ) * log 6) / finrank ℚ F := by
    field_simp
  rw [h4, ← add_div, ← add_div, ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) hd.le

theorem w719474 : w643207 := by
  intro hloc w341614 w509122 hgcd F _ _ W ε B hΔ hε w992630 hB habc
  have w667311 : log 2 < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have he := Real.exp_one_gt_d9
  have w599581 : log 6 < 2 := by
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [Real.exp_one_pow]; norm_num
    rw [Real.log_lt_iff_lt_exp (by norm_num), h2]
    nlinarith
  have w403163 : log 1728 < 9 := by
    have w004267 : Real.exp 9 = Real.exp 1 ^ 9 := by rw [Real.exp_one_pow]; norm_num
    rw [Real.log_lt_iff_lt_exp (by norm_num), w004267]
    have w353514 : (2.7 : ℝ) ^ 9 < Real.exp 1 ^ 9 :=
      pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    norm_num at w353514 ⊢
    linarith
  have w745834 : 0 ≤ log 6 := Real.log_nonneg (by norm_num)
  have w547010 : 0 ≤ log 1728 := Real.log_nonneg (by norm_num)
  have hf : 0 ≤ w372971 W := div_nonneg (finsum_nonneg fun v =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)
  have w639332 : 0 ≤ (1 - 5 * ε) / 6 := by linarith
  by_cases hc : W.c₄ ≠ 0 ∧ W.c₆ ≠ 0
  · obtain ⟨hc₄, w857313⟩ := hc
    have w774704 := habc hc₄ w857313
    obtain ⟨-, h3, h2⟩ := w341614 F W hΔ hc₄ w857313
    have hn := hgcd F W hΔ hc₄ w857313
    have hl := w188523 hloc hΔ hc₄ w857313
    have hG : 0 ≤ (∑ᶠ v : HeightOneSpectrum (𝓞 F), (w291182 v W : ℝ) *
        log (Ideal.absNorm v.asIdeal)) / finrank ℚ F :=
      div_nonneg (finsum_nonneg fun v => mul_nonneg (by exact_mod_cast w754844 v hΔ hc₄ w857313)
        (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)
    generalize (∑ᶠ v : HeightOneSpectrum (𝓞 F), (w291182 v W : ℝ) *
        log (Ideal.absNorm v.asIdeal)) / finrank ℚ F = G at hl hG h3 h2 hn
    generalize (∑ᶠ v : HeightOneSpectrum (𝓞 F), (w033364 v W : ℝ) *
        log (Ideal.absNorm v.asIdeal)) / finrank ℚ F = A at hl h3
    generalize (∑ᶠ v : HeightOneSpectrum (𝓞 F), (w932616 v W : ℝ) *
        log (Ideal.absNorm v.asIdeal)) / finrank ℚ F = w808137 at hl h2
    generalize w647290 (w420111 W / 1728) = N at hl w774704
    generalize ht (w420111 W / 1728) = h at w774704 h3 h2 hn
    generalize w372971 W = f at hl hf ⊢
    generalize w021869 W = n at hn ⊢
    have e1 : N ≤ (h + G) / 3 + (h + G + log 2) / 2 + f + 4 * log 6 - G := by linarith
    have e2 := mul_le_mul_of_nonneg_left e1 (by linarith : (0 : ℝ) ≤ 1 + ε)
    have w694113 : 0 ≤ ε * G := mul_nonneg hε.le hG
    have w033666 := mul_le_mul_of_nonneg_left hn w639332
    nlinarith
  · have hc' : W.c₄ = 0 ∨ W.c₆ = 0 := by tauto
    have hs := w509122 F W hΔ hc'
    have w220495 : ∀ σ : F →+* ℂ, log (max 1 ‖σ (w420111 W)‖) ≤ log 1728 := by
      intro σ
      rcases hc' with h | h
      · simp [w420111, h, w547010]
      · have hj : w420111 W = 1728 := by
          rw [w420111, div_eq_iff hΔ]
          linear_combination (-1 : F) * W.c_relation + W.c₆ * h
        rw [hj, map_ofNat]
        norm_num
    have w075085 : (∑ σ : F →+* ℂ, log (max 1 ‖σ (w420111 W)‖)) / finrank ℚ F ≤ log 1728 := by
      have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
      rw [div_le_iff₀ hd]
      calc ∑ σ : F →+* ℂ, log (max 1 ‖σ (w420111 W)‖) ≤ ∑ _σ : F →+* ℂ, log 1728 :=
            Finset.sum_le_sum fun σ _ => w220495 σ
        _ = log 1728 * finrank ℚ F := by
            rw [Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card, nsmul_eq_mul]
            ring
    have w867565 : w021869 W ≤ 5 * w372971 W + 12 * log 6 + log 1728 := by
      rw [w021869]
      linarith
    generalize w372971 W = f at hf w867565 ⊢
    generalize w021869 W = n at w867565 ⊢
    have w033666 := mul_le_mul_of_nonneg_left w867565 w639332
    have w574061 : 0 ≤ ε * (5 * f + 12 * log 6 + log 1728) := mul_nonneg hε.le (by linarith)
    have w727708 : 0 ≤ ε * (f + 9 - log 2) := mul_nonneg hε.le (by linarith)
    nlinarith

end w387988
