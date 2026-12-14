module
public import P.M22568
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

public section

namespace w387988

open IsDedekindDomain NumberField Real Module Height w351061

variable {F : Type} [Field F] [NumberField F]

section Local

variable (v : HeightOneSpectrum (𝓞 F))

private lemma w094742 {x : F} (hx : x ≠ 0) :
    v.valuation F x = WithZero.exp (-w698702 v x) := by
  rw [w698702, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx)]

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

private lemma w673848 {x : F} (hx : x ≠ 0) (h : v.valuation F x = 1) : w698702 v x = 0 := by
  rw [w094742 v hx, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero] at h
  exact h

private lemma w647529 {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a - b ≠ 0) :
    min (w698702 v a) (w698702 v b) ≤ w698702 v (a - b) := by
  have h := Valuation.map_sub (v.valuation F) a b
  rw [w094742 v hab, w094742 v ha, w094742 v hb] at h
  rcases le_total (-w698702 v a) (-w698702 v b) with h' | h'
  · rw [max_eq_right (WithZero.exp_le_exp.2 h'), WithZero.exp_le_exp] at h
    omega
  · rw [max_eq_left (WithZero.exp_le_exp.2 h'), WithZero.exp_le_exp] at h
    omega

private lemma w037502 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (w148024 : W.c₄ ≠ 0) :
    w698702 v (w420111 W / 1728) = 3 * w698702 v W.c₄ - w698702 v W.Δ - w698702 v (1728 : F) := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have e : w420111 W / 1728 = W.c₄ ^ 3 * (W.Δ⁻¹ * (1728 : F)⁻¹) := by
    rw [w420111]
    ring
  rw [e, w241310 v (pow_ne_zero 3 w148024) (mul_ne_zero (inv_ne_zero hΔ) (inv_ne_zero h1728)),
    w241310 v (inv_ne_zero hΔ) (inv_ne_zero h1728), w978745, w747972, w747972]
  push_cast
  ring

private lemma w569668 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (w148024 : W.c₄ ≠ 0)
    (w833170 : W.c₆ ≠ 0) :
    (w029572 v W : ℤ) + w698702 v (1728 : F) ≤
      max 0 (-w698702 v (w420111 W / 1728)) + w291182 v W := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hrel : W.c₆ ^ 2 = W.c₄ ^ 3 - 1728 * W.Δ := by linear_combination W.c_relation
  have w911673 : min (w698702 v (W.c₄ ^ 3)) (w698702 v (1728 * W.Δ)) ≤ w698702 v (W.c₆ ^ 2) := by
    rw [hrel]
    exact w647529 v (pow_ne_zero 3 w148024) (mul_ne_zero h1728 hΔ)
      (hrel ▸ pow_ne_zero 2 w833170)
  rw [w978745, w978745, w241310 v h1728 hΔ] at w911673
  rw [w037502 v hΔ w148024]
  simp only [w291182, w033364, w932616, w914237]
  push_cast at w911673 ⊢
  omega

end Local

section Finite

private lemma w841836 (v : HeightOneSpectrum (𝓞 F)) :
    0 < log (Ideal.absNorm v.asIdeal : ℝ) :=
  Real.log_pos (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)

private lemma w439925 {e : NNReal} (he : e ≠ 0) (n : ℤ) :
    WithZeroMulInt.toNNReal he (WithZero.exp n) = e ^ n := by
  rw [WithZeroMulInt.toNNReal_neg_apply he WithZero.exp_ne_zero]
  rfl

private lemma w846834 (v : HeightOneSpectrum (𝓞 F)) {y : F} (hy : y ≠ 0) :
    FinitePlace.mk v y = (Ideal.absNorm v.asIdeal : ℝ) ^ (-w698702 v y) := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', w094742 v hy, w439925]
  push_cast
  rfl

private lemma w867774 (v : HeightOneSpectrum (𝓞 F)) {y : F} (hy : y ≠ 0) :
    log (FinitePlace.mk v y) = -(w698702 v y : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  rw [w846834 v hy, Real.log_zpow]
  push_cast
  ring

private lemma w646377 (v : HeightOneSpectrum (𝓞 F)) {y : F} (hy : y ≠ 0) :
    posLog (FinitePlace.mk v y) =
      ((max 0 (-w698702 v y) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  rw [posLog, w867774 v hy]
  have hL := w841836 v
  rcases le_total 0 (-w698702 v y) with h | h
  · rw [max_eq_right h, max_eq_right]
    · push_cast
      ring
    · have : (0 : ℝ) ≤ -(w698702 v y : ℝ) := by exact_mod_cast h
      nlinarith
  · rw [max_eq_left h, max_eq_left]
    · simp
    · have : -(w698702 v y : ℝ) ≤ 0 := by exact_mod_cast h
      nlinarith

private lemma w707546 (y : F) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) ↦
      posLog (FinitePlace.mk v y)).Finite := by
  by_cases hy : y = 0
  · convert Set.finite_empty
    ext v
    simp [hy]
  have h : (Function.mulSupport fun w : FinitePlace F ↦ w y).Finite :=
    FinitePlace.hasFiniteMulSupport hy
  have hinj : Function.Injective fun v : HeightOneSpectrum (𝓞 F) ↦ FinitePlace.mk v :=
    FinitePlace.equivHeightOneSpectrum.symm.injective
  refine (h.preimage fun a _ b _ hab ↦ hinj hab).subset fun v w573381 ↦ ?_
  simp only [Function.mem_support, Set.mem_preimage, Function.mem_mulSupport] at w573381 ⊢
  intro h1
  exact w573381 (by rw [h1, Real.posLog_one])

private lemma w907638 {y : F} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y ≠ 1}.Finite := by
  refine ((w707546 y).union (w707546 y⁻¹)).subset fun v w573381 ↦ ?_
  have hv' : w698702 v y ≠ 0 := by
    intro h
    apply w573381
    rw [w094742 v hy, h, neg_zero, WithZero.exp_zero]
  have hL := w841836 v
  simp only [Set.mem_union, Function.mem_support]
  rw [w646377 v hy, w646377 v (inv_ne_zero hy), w747972]
  rcases lt_or_gt_of_ne hv' with h | h
  · left
    have : (0 : ℝ) < ((max 0 (-w698702 v y) : ℤ) : ℝ) := by
      exact_mod_cast (lt_max_of_lt_right (by omega))
    positivity
  · right
    have : (0 : ℝ) < ((max 0 (- -w698702 v y) : ℤ) : ℝ) := by
      exact_mod_cast (lt_max_of_lt_right (by omega))
    positivity

private lemma w667229 (y : F) :
    {v : HeightOneSpectrum (𝓞 F) | ¬ w601363 v y 0}.Finite := by
  by_cases hy : y = 0
  · convert Set.finite_empty
    ext v
    simp [w601363, hy]
  refine (w907638 hy).subset fun v w573381 h ↦ w573381 ?_
  simp [w601363, h]

private lemma w575876 {v : HeightOneSpectrum (𝓞 F)} {W : WeierstrassCurve F}
    (hW : w737083 v W) (hΔ : v.valuation F W.Δ = 1) : w029572 v W = 0 := by
  refine Nat.sInf_eq_zero.2 (Or.inl ⟨W, ⟨⟨1, (one_smul _ _).symm⟩, hW⟩, ?_⟩)
  simp only [w601363, hΔ, zero_add, Nat.cast_one]
  rw [← WithZero.exp_zero, WithZero.exp_le_exp]
  omega

private def w741050 (W : WeierstrassCurve F) : Set (HeightOneSpectrum (𝓞 F)) :=
  {v | ¬ w737083 v W} ∪ {v | v.valuation F W.Δ ≠ 1} ∪ {v | v.valuation F W.c₄ ≠ 1} ∪
    {v | v.valuation F W.c₆ ≠ 1} ∪ {v | v.valuation F (1728 : F) ≠ 1}

private lemma w406155 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (w148024 : W.c₄ ≠ 0)
    (w833170 : W.c₆ ≠ 0) : (w741050 W).Finite := by
  refine ((((?_ : Set.Finite _).union (w907638 hΔ)).union
    (w907638 w148024)).union (w907638 w833170)).union
    (w907638 (by norm_num))
  refine ((((w667229 W.a₁).union (w667229 W.a₂)).union
    (w667229 W.a₃)).union ((w667229 W.a₄).union
    (w667229 W.a₆))).subset fun v w573381 ↦ ?_
  simp only [Set.mem_ofPred_eq, w737083, not_and_or] at w573381
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  tauto

private lemma w562988 {W : WeierstrassCurve F} {v : HeightOneSpectrum (𝓞 F)}
    (hΔ : W.Δ ≠ 0) (w148024 : W.c₄ ≠ 0) (w833170 : W.c₆ ≠ 0) (w573381 : v ∉ w741050 W) :
    w029572 v W = 0 ∧ w698702 v (1728 : F) = 0 ∧ w291182 v W = 0 := by
  simp only [w741050, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at w573381
  obtain ⟨⟨⟨⟨hW, w684780⟩, w085552⟩, w626395⟩, w191725⟩ := w573381
  have hn := w575876 hW w684780
  have h1728 := w673848 v (by norm_num) w191725
  have w679379 := w673848 v hΔ w684780
  have w190211 := w673848 v w148024 w085552
  have w295840 := w673848 v w833170 w626395
  refine ⟨hn, h1728, ?_⟩
  simp only [w291182, w033364, w932616, w914237, hn, h1728, w679379, w190211, w295840]
  norm_num

private lemma w529913 :
    ∑ᶠ v : HeightOneSpectrum (𝓞 F), (w698702 v (1728 : F) : ℝ) * log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * log 1728 := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have w728137 := FinitePlace.prod_eq_inv_abs_norm h1728
  have hnorm : Algebra.norm ℚ (1728 : F) = 1728 ^ finrank ℚ F := by
    rw [show (1728 : F) = algebraMap ℚ F 1728 by norm_num, Algebra.norm_algebraMap]
  rw [hnorm] at w728137
  have w463900 := congrArg Real.log w728137
  rw [Real.log_finprod (f := fun w : FinitePlace F ↦ w (1728 : F))
    fun w ↦ FinitePlace.pos_iff.2 h1728] at w463900
  have h1 : ∑ᶠ v : HeightOneSpectrum (𝓞 F), log (FinitePlace.mk v (1728 : F)) =
      ∑ᶠ w : FinitePlace F, log (w (1728 : F)) :=
    finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f := fun w ↦ log (w (1728 : F)))
  rw [← h1] at w463900
  have h2 : ∀ v : HeightOneSpectrum (𝓞 F), (w698702 v (1728 : F) : ℝ) *
      log (Ideal.absNorm v.asIdeal) = -log (FinitePlace.mk v (1728 : F)) := by
    intro v
    rw [w867774 v h1728]
    ring
  simp_rw [h2]
  rw [finsum_neg_distrib, w463900]
  push_cast
  rw [abs_of_pos (by positivity), Real.log_inv, Real.log_pow]
  ring

end Finite

private lemma w247412 (f : ℝ → ℝ) (y : F) :
    ∑ σ : F →+* ℂ, f ‖σ y‖ = ∑ w : InfinitePlace F, (w.mult : ℝ) * f (w y) := by
  classical
  rw [← Finset.univ.sum_fiberwise (fun φ ↦ InfinitePlace.mk φ)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Finset.sum_congr rfl (g := fun _ ↦ f (w y)), Finset.sum_const,
    InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
  intro φ hφ
  obtain rfl := (Finset.mem_filter.1 hφ).2
  rfl

private lemma w326737 (W : WeierstrassCurve F) :
    ∑ σ : F →+* ℂ, log (max 1 ‖σ (w420111 W)‖) ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * posLog (w (w420111 W / 1728)) +
        finrank ℚ F * log 1728 := by
  rw [← w247412 (fun t ↦ posLog t)]
  have h : ∀ σ : F →+* ℂ, log (max 1 ‖σ (w420111 W)‖) ≤ log 1728 + posLog ‖σ (w420111 W / 1728)‖ := by
    intro σ
    have e : w420111 W = 1728 * (w420111 W / 1728) := by
      rw [mul_div_cancel₀ _ (by norm_num)]
    rw [← Real.posLog_eq_log_max_one (norm_nonneg _), e, map_mul, norm_mul, map_ofNat,
      mul_div_cancel_left₀ _ (by norm_num : (1728 : F) ≠ 0)]
    calc posLog (‖(1728 : ℂ)‖ * ‖σ (w420111 W / 1728)‖)
        ≤ posLog ‖(1728 : ℂ)‖ + posLog ‖σ (w420111 W / 1728)‖ := Real.posLog_mul
      _ = log 1728 + posLog ‖σ (w420111 W / 1728)‖ := by
        rw [Real.posLog_eq_log (by norm_num)]
        norm_num
  calc ∑ σ : F →+* ℂ, log (max 1 ‖σ (w420111 W)‖)
      ≤ ∑ σ : F →+* ℂ, (log 1728 + posLog ‖σ (w420111 W / 1728)‖) := Finset.sum_le_sum fun σ _ ↦ h σ
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Embeddings.card,
        nsmul_eq_mul]
      ring

theorem w472937 : w003032 := by
  intro F _ _ W hΔ w148024 w833170
  set x := w420111 W / 1728 with hx
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have hS := w406155 hΔ w148024 w833170
  have hsub : ∀ f : HeightOneSpectrum (𝓞 F) → ℝ, (∀ v, v ∉ w741050 W → f v = 0) →
      (Function.support f).Finite := fun f hf ↦
    hS.subset fun v w573381 ↦ by_contra fun h ↦ w573381 (hf v h)
  have w536902 :
      (Function.support fun v ↦ (w029572 v W : ℝ) * log (Ideal.absNorm v.asIdeal)).Finite :=
    hsub _ fun v w573381 ↦ by simp [(w562988 hΔ w148024 w833170 w573381).1]
  have w091161 :
      (Function.support fun v ↦ (w698702 v (1728 : F) : ℝ) * log (Ideal.absNorm v.asIdeal)).Finite :=
    hsub _ fun v w573381 ↦ by simp [(w562988 hΔ w148024 w833170 w573381).2.1]
  have w812366 :
      (Function.support fun v ↦ (w291182 v W : ℝ) * log (Ideal.absNorm v.asIdeal)).Finite :=
    hsub _ fun v w573381 ↦ by simp [(w562988 hΔ w148024 w833170 w573381).2.2]
  have w721981 := w707546 x
  have hloc : ∀ v, (w029572 v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
      (w698702 v (1728 : F) : ℝ) * log (Ideal.absNorm v.asIdeal) ≤
      posLog (FinitePlace.mk v x) + (w291182 v W : ℝ) * log (Ideal.absNorm v.asIdeal) := by
    intro v
    have hx0 : x ≠ 0 := div_ne_zero (div_ne_zero (pow_ne_zero 3 w148024) hΔ) (by norm_num)
    rw [w646377 v hx0]
    have h := w569668 v hΔ w148024 w833170
    have w980278 := w841836 v
    have h' : (w029572 v W : ℝ) + (w698702 v (1728 : F) : ℝ) ≤
        ((max 0 (-w698702 v x) : ℤ) : ℝ) + (w291182 v W : ℝ) := by
      exact_mod_cast h
    have key := mul_le_mul_of_nonneg_right h' w980278.le
    linarith [key]
  have hfin : ∑ᶠ v, (w029572 v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
      ∑ᶠ v, (w698702 v (1728 : F) : ℝ) * log (Ideal.absNorm v.asIdeal) ≤
      ∑ᶠ v, posLog (FinitePlace.mk v x) +
        ∑ᶠ v, (w291182 v W : ℝ) * log (Ideal.absNorm v.asIdeal) := by
    rw [← finsum_add_distrib w536902 w091161, ← finsum_add_distrib w721981 w812366]
    exact finsum_le_finsum (w536902.union w091161 |>.subset (Function.support_add _ _))
      (w721981.union w812366 |>.subset (Function.support_add _ _)) hloc
  have h1728 : ∑ᶠ v, (w698702 v (1728 : F) : ℝ) * log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * log 1728 :=
    w529913
  have w774704 : logHeight₁ x = ∑ w : InfinitePlace F, (w.mult : ℝ) * posLog (w x) +
      ∑ᶠ v : HeightOneSpectrum (𝓞 F), posLog (FinitePlace.mk v x) := by
    rw [NumberField.logHeight₁_eq]
    congr 1
    exact (finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
      (f := fun w ↦ posLog (w x))).symm
  have w075085 := w326737 W
  rw [← hx] at w075085
  unfold w021869 w072606 ht
  rw [← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hd.le
  rw [w774704]
  linarith

end w387988
