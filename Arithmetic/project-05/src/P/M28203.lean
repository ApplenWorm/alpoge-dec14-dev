module
public import P.M44073
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module Height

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

private lemma w411452 (x : F) : w698702 v (-x) = w698702 v x := by
  simp only [w698702, Valuation.map_neg]

private lemma v491841 {x : F} (hx : x ≠ 0) :
    v.valuation F x = 1 ↔ w698702 v x = 0 := by
  rw [w094742 v hx, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero]

private lemma w312105 {x : F} (hx : x ≠ 0) (h : w601363 v x 0) : 0 ≤ w698702 v x := by
  simpa using (w075886 v hx 0).1 h

private lemma w092171 (k : ℕ) (hk : (k : F) ≠ 0) : 0 ≤ w698702 v (k : F) := by
  refine w312105 v hk ?_
  have h := v.valuation_le_one (K := F) (k : 𝓞 F)
  simpa [w601363] using h

private lemma w647529 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x - y ≠ 0) :
    min (w698702 v x) (w698702 v y) ≤ w698702 v (x - y) := by
  have h := Valuation.map_sub (v.valuation F) x y
  rw [w094742 v hx, w094742 v hy, w094742 v hxy] at h
  rcases le_max_iff.1 h with h | h <;> rw [WithZero.exp_le_exp] at h <;> omega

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

private lemma w400005 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) :
    w698702 v W.Δ = w029572 v W + 12 * w914237 v W := by
  obtain ⟨W', hW', w159613⟩ : ∃ W', w116968 v W W' ∧ ¬ w601363 v W'.Δ (w029572 v W + 1) :=
    Nat.sInf_mem (w144128 v W hΔ)
  obtain ⟨⟨C, rfl⟩, hint⟩ := hW'
  have hu : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  have w870431 : (C • W).Δ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ hu) hΔ
  have w546415 : 0 ≤ w698702 v (C • W).Δ := by
    refine w312105 v w870431 ?_
    obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := hint
    have hmem : ∀ y : F, w601363 v y 0 → y ∈ (v.valuation F).integer := fun y h => by
      simpa [w601363, Valuation.mem_integer_iff] using h
    let W₀ : WeierstrassCurve (v.valuation F).integer :=
      ⟨⟨_, hmem _ h₁⟩, ⟨_, hmem _ h₂⟩, ⟨_, hmem _ h₃⟩, ⟨_, hmem _ h₄⟩, ⟨_, hmem _ h₆⟩⟩
    have hW : W₀.map (v.valuation F).integer.subtype = C • W := by
      ext <;> rfl
    have := W₀.Δ.2
    rw [Valuation.mem_integer_iff] at this
    simpa [w601363, ← hW, WeierstrassCurve.map_Δ] using this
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
  rw [w241310 v (pow_ne_zero _ hu) hΔ, w978745] at w534402
  push_cast at w534402
  unfold w914237
  omega

private lemma w907506 : 0 ≤ w698702 v (1728 : F) := by
  exact_mod_cast w092171 v 1728 (by norm_num)

private lemma w284647 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (w857313 : W.c₆ ≠ 0) :
    w698702 v (w420111 W / 1728) = 3 * w698702 v W.c₄ - w698702 v W.Δ - w698702 v (1728 : F) ∧
      w698702 v (w420111 W / 1728 - 1) = 2 * w698702 v W.c₆ - w698702 v W.Δ - w698702 v (1728 : F) := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hx : w420111 W / 1728 = W.c₄ ^ 3 * W.Δ⁻¹ * (1728 : F)⁻¹ := by
    rw [w420111]
    ring
  have hx1 : w420111 W / 1728 - 1 = W.c₆ ^ 2 * W.Δ⁻¹ * (1728 : F)⁻¹ := by
    rw [w420111]
    field_simp
    linear_combination -W.c_relation
  constructor
  · rw [hx, w241310 v (mul_ne_zero (pow_ne_zero _ hc₄) (inv_ne_zero hΔ)) (inv_ne_zero h1728),
      w241310 v (pow_ne_zero _ hc₄) (inv_ne_zero hΔ), w978745, w747972, w747972]
    push_cast
    ring
  · rw [hx1, w241310 v (mul_ne_zero (pow_ne_zero _ w857313) (inv_ne_zero hΔ)) (inv_ne_zero h1728),
      w241310 v (pow_ne_zero _ w857313) (inv_ne_zero hΔ), w978745, w747972, w747972]
    push_cast
    ring

private lemma w888845 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (w857313 : W.c₆ ≠ 0) :
    (w029572 v W : ℤ) ≤ max 0 (-w698702 v (w420111 W / 1728)) + w291182 v W ∧
      3 * w033364 v W ≤ max 0 (w698702 v (w420111 W / 1728)) + w291182 v W ∧
      2 * w932616 v W ≤ max 0 (w698702 v (w420111 W / 1728 - 1)) + w291182 v W := by
  have hshift := w400005 v hΔ
  have o := w907506 v
  obtain ⟨w148394, w120093⟩ := w284647 v hΔ hc₄ w857313
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hk : (1728 : F) * W.Δ ≠ 0 := mul_ne_zero h1728 hΔ
  have e₁ := W.c_relation
  have u₁ := w647529 v (pow_ne_zero 3 hc₄) (pow_ne_zero 2 w857313) (e₁ ▸ hk)
  rw [← e₁, w241310 v h1728 hΔ, w978745, w978745] at u₁
  have e₂ : W.c₄ ^ 3 - 1728 * W.Δ = W.c₆ ^ 2 := by linear_combination -e₁
  have w188269 := w647529 v (pow_ne_zero 3 hc₄) hk (e₂ ▸ pow_ne_zero 2 w857313)
  rw [e₂, w241310 v h1728 hΔ, w978745, w978745] at w188269
  have e₃ : W.c₆ ^ 2 - -(1728 * W.Δ) = W.c₄ ^ 3 := by linear_combination e₁
  have u₃ := w647529 v (pow_ne_zero 2 w857313) (neg_ne_zero.2 hk)
    (e₃ ▸ pow_ne_zero 3 hc₄)
  rw [e₃, w411452, w241310 v h1728 hΔ, w978745, w978745] at u₃
  unfold w291182 w033364 w932616
  rw [w148394, w120093]
  push_cast at u₁ w188269 u₃ ⊢
  omega

private lemma w451559 : 0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) :=
  Real.log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le)

private lemma w646377 {y : F} (hy : y ≠ 0) :
    log⁺ (FinitePlace.equivHeightOneSpectrum.symm v y) =
      ((max 0 (-w698702 v y) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding',
    w094742 v hy, WithZero.exp_eq_coe_ofAdd,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.coe_ne_zero]
  simp only [WithZero.unzero_coe, toAdd_ofAdd, NNReal.coe_zpow, NNReal.coe_natCast]
  rw [show ∀ r : ℝ, log⁺ r = max 0 (log r) from fun r => rfl, Real.log_zpow, Int.cast_max,
    Int.cast_zero, max_mul_of_nonneg _ _ (w451559 v), zero_mul]

end Local

section w854257

variable {F : Type} [Field F] [NumberField F]

private lemma w856339 {y : F} (hy : y ≠ 0) :
    ∑ᶠ v : HeightOneSpectrum (𝓞 F),
        ((max 0 (-w698702 v y) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) ≤ logHeight₁ y := by
  rw [NumberField.logHeight₁_eq]
  have hinf : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * log⁺ (w y) :=
    Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  have hfin : ∑ᶠ w : FinitePlace F, log⁺ (w y) = ∑ᶠ v : HeightOneSpectrum (𝓞 F),
      ((max 0 (-w698702 v y) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
    rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    exact finsum_congr fun v => w646377 v hy
  linarith

private lemma w129550 {y : F} (hy : y ≠ 0) :
    ∑ᶠ v : HeightOneSpectrum (𝓞 F),
        ((max 0 (w698702 v y) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) ≤ logHeight₁ y := by
  have h := w856339 (inv_ne_zero hy)
  simp only [w747972, neg_neg] at h
  rwa [Height.logHeight₁_inv] at h

private lemma w907638 {y : F} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y ≠ 1}.Finite := by
  have h : (Function.mulSupport fun w : FinitePlace F => w y).Finite :=
    FinitePlace.hasFiniteMulSupport hy
  refine (h.preimage FinitePlace.equivHeightOneSpectrum.symm.injective.injOn).subset ?_
  intro v w573381
  simp only [Set.mem_preimage, Function.mem_mulSupport, Set.mem_ofPred_eq] at w573381 ⊢
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding', ne_eq,
    NNReal.coe_eq_one, WithZeroMulInt.toNNReal_eq_one_iff _ _
      (ne_of_gt (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v))]
  exact w573381

private lemma w310588 (y : F) :
    {v : HeightOneSpectrum (𝓞 F) | ¬ w601363 v y 0}.Finite := by
  by_cases hy : y = 0
  · simp [w601363, hy]
  refine (w907638 hy).subset fun v w573381 => ?_
  simp only [Set.mem_ofPred_eq] at w573381 ⊢
  intro h
  exact w573381 (by simp [w601363, h])

private lemma w825752 {S : Set (HeightOneSpectrum (𝓞 F))} (hS : S.Finite)
    {f g h : HeightOneSpectrum (𝓞 F) → ℤ} (hf : ∀ v ∉ S, f v = 0) (hg : ∀ v ∉ S, g v = 0)
    (hh : ∀ v ∉ S, h v = 0) (hle : ∀ v, f v ≤ g v + h v) :
    ∑ᶠ v, (f v : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) ≤
      ∑ᶠ v, (g v : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) +
        ∑ᶠ v, (h v : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  have fin : ∀ k : HeightOneSpectrum (𝓞 F) → ℤ, (∀ v ∉ S, k v = 0) →
      (Function.support fun v => (k v : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)).Finite :=
    fun k hk => hS.subset fun v w573381 => by
      by_contra w651042
      exact w573381 (by simp [hk v w651042])
  rw [← finsum_add_distrib (fin g hg) (fin h hh)]
  refine finsum_le_finsum (fin f hf) ?_ fun v => ?_
  · refine (fin (g + h) fun v w573381 => by simp [hg v w573381, hh v w573381]).subset fun v w573381 => ?_
    simp only [Function.mem_support, Pi.add_apply, Int.cast_add] at w573381 ⊢
    rwa [← add_mul] at w573381
  · rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by rw [← Int.cast_add]; exact Int.cast_le.2 (hle v))
      (w451559 v)

end w854257

theorem w742034 : w309048 := by
  intro F _ _ W hΔ hc₄ w857313
  set x := w420111 W / 1728 with w099048
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hx0 : x ≠ 0 := by
    rw [w099048, w420111]
    exact div_ne_zero (div_ne_zero (pow_ne_zero _ hc₄) hΔ) h1728
  have w709511 : x - 1 ≠ 0 := by
    rw [w099048, w420111, sub_ne_zero]
    intro h
    rw [div_div, div_eq_one_iff_eq (mul_ne_zero hΔ h1728)] at h
    apply w857313
    have := W.c_relation
    have h2 : W.c₆ ^ 2 = 0 := by linear_combination h + this
    exact pow_eq_zero_iff (two_ne_zero) |>.1 h2
  set S : Set (HeightOneSpectrum (𝓞 F)) :=
    {v | ¬ w601363 v W.a₁ 0} ∪ {v | ¬ w601363 v W.a₂ 0} ∪ {v | ¬ w601363 v W.a₃ 0} ∪
      {v | ¬ w601363 v W.a₄ 0} ∪ {v | ¬ w601363 v W.a₆ 0} ∪ {v | v.valuation F W.Δ ≠ 1} ∪
      {v | v.valuation F W.c₄ ≠ 1} ∪ {v | v.valuation F W.c₆ ≠ 1} ∪
      {v | v.valuation F (1728 : F) ≠ 1} with w677583
  have hS : S.Finite := by
    simp only [w677583]
    exact ((((((((w310588 _).union (w310588 _)).union
      (w310588 _)).union (w310588 _)).union (w310588 _)).union
      (w907638 hΔ)).union (w907638 hc₄)).union
      (w907638 w857313)).union (w907638 h1728)
  have out : ∀ v ∉ S, w029572 v W = 0 ∧ w033364 v W = 0 ∧ w932616 v W = 0 ∧
      w291182 v W = 0 ∧ w698702 v x = 0 ∧ w698702 v (x - 1) = 0 := by
    intro v w573381
    simp only [w677583, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at w573381
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₆⟩, w684780⟩, w069589⟩, w705536⟩, w191725⟩ := w573381
    rw [v491841 v hΔ] at w684780
    rw [v491841 v hc₄] at w069589
    rw [v491841 v w857313] at w705536
    rw [v491841 v h1728] at w191725
    have hn : w029572 v W = 0 := by
      refine Nat.le_zero.1 (Nat.sInf_le ⟨W, ⟨⟨1, (one_smul _ _).symm⟩, h₁, h₂, h₃, h₄, h₆⟩, ?_⟩)
      rw [w075886 v hΔ]
      omega
    have hs : w914237 v W = 0 := by
      simp [w914237, hn, w684780]
    obtain ⟨w148394, w120093⟩ := w284647 v hΔ hc₄ w857313
    refine ⟨hn, ?_, ?_, ?_, ?_, ?_⟩
    · simp [w033364, hs, w069589]
    · simp [w932616, hs, w705536]
    · simp [w291182, w033364, w932616, hs, w069589, w705536, hn, w191725]
    · rw [w148394]
      omega
    · rw [w120093]
      omega
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hH : ht x = logHeight₁ x / finrank ℚ F := rfl
  rw [hH]
  set G := ∑ᶠ v : HeightOneSpectrum (𝓞 F), (w291182 v W : ℝ) * log (Ideal.absNorm v.asIdeal)
  refine ⟨?_, ?_, ?_⟩
  · have key := w825752 hS (f := fun v => (w029572 v W : ℤ))
      (g := fun v => max 0 (-w698702 v x)) (h := fun v => w291182 v W)
      (fun v w573381 => by simp [(out v w573381).1]) (fun v w573381 => by simp [(out v w573381).2.2.2.2.1])
      (fun v w573381 => (out v w573381).2.2.2.1) (fun v => (w888845 v hΔ hc₄ w857313).1)
    have hp := w856339 (F := F) hx0
    simp only [Int.cast_natCast] at key
    rw [w072606, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hd.le
  · have key := w825752 hS (f := fun v => 3 * w033364 v W)
      (g := fun v => max 0 (w698702 v x)) (h := fun v => w291182 v W)
      (fun v w573381 => by simp [(out v w573381).2.1]) (fun v w573381 => by simp [(out v w573381).2.2.2.2.1])
      (fun v w573381 => (out v w573381).2.2.2.1) (fun v => (w888845 v hΔ hc₄ w857313).2.1)
    have hz := w129550 (F := F) hx0
    rw [mul_div_assoc', mul_finsum, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hd.le
    simp only [Int.cast_mul, Int.cast_ofNat, mul_assoc] at key
    linarith
  · have key := w825752 hS (f := fun v => 2 * w932616 v W)
      (g := fun v => max 0 (w698702 v (x - 1))) (h := fun v => w291182 v W)
      (fun v w573381 => by simp [(out v w573381).2.2.1]) (fun v w573381 => by simp [(out v w573381).2.2.2.2.2])
      (fun v w573381 => (out v w573381).2.2.2.1) (fun v => (w888845 v hΔ hc₄ w857313).2.2)
    have hz := w129550 (F := F) w709511
    have hsub := Height.logHeight₁_sub_le x (1 : F)
    rw [Height.logHeight₁_one, NumberField.totalWeight_eq_finrank] at hsub
    simp only [Int.cast_mul, Int.cast_ofNat, mul_assoc] at key
    rw [mul_div_assoc', mul_finsum, ← add_div,
      show log 2 = (finrank ℚ F : ℝ) * log 2 / finrank ℚ F by field_simp, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hd.le
    linarith

end w387988
