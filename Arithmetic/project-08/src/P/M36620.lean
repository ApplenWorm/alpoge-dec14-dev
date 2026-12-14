module

public import P.M05780

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w081155
universe u

theorem w041666 {I : Type*} {l : Filter I} {g : I → ℝ → ℝ} {G : ℝ → ℝ} (hg : ∀ i, Antitone (g i))
    (hG : Antitone G) (cont : ContinuousAt G 0)
    (h : ∀ a b, Tendsto (fun i => ∫ t in a..b, g i t) l (𝓝 (∫ t in a..b, G t))) :
    Tendsto (fun i => g i 0) l (𝓝 (G 0)) := by
  have low : ∀ {f : ℝ → ℝ}, Antitone f → ∀ {a b}, a ≤ b → (b - a) * f b ≤ ∫ t in a..b, f t := fun hf a b hab => by
    simpa using intervalIntegral.integral_mono_on (μ := volume) hab intervalIntegrable_const hf.intervalIntegrable
      fun t ht => hf ht.2
  have high : ∀ {f : ℝ → ℝ}, Antitone f → ∀ {a b}, a ≤ b → ∫ t in a..b, f t ≤ (b - a) * f a := fun hf a b hab => by
    simpa using intervalIntegral.integral_mono_on (μ := volume) hab hf.intervalIntegrable intervalIntegrable_const
      fun t ht => hf ht.1
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨δ, hc', hδ⟩ := (((cont.eventually (lt_mem_nhds hc)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    have w472162 : 0 < δ - 0 := sub_pos.2 hδ
    filter_upwards [(h 0 δ).eventually (lt_mem_nhds ((mul_lt_mul_of_pos_left hc' w472162).trans_le (low hG hδ.le)))]
      with i hi using lt_of_mul_lt_mul_left (hi.trans_le (high (hg i) hδ.le)) w472162.le
  · obtain ⟨δ, hc', hδ⟩ := (((cont.eventually (gt_mem_nhds hc)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
    have w472162 : 0 < 0 - δ := sub_pos.2 hδ
    filter_upwards [(h δ 0).eventually (gt_mem_nhds ((high hG hδ.le).trans_lt (mul_lt_mul_of_pos_left hc' w472162)))]
      with i hi using lt_of_mul_lt_mul_left ((low (hg i) hδ.le).trans_lt hi) w472162.le

variable {K : Type} [Field K] {M : w322504.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

def w917990 (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) : ℝ :=
  w322504.w553964 (w104239 v fun i => (y i).step (b - β i))

omit [Fintype κ] in
theorem w168976 (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) : Antitone (w917990 v y β) :=
  fun _ _ h => w168669 (w646740 v fun i => (y i).anti (sub_le_sub_right h _))

theorem w143451 (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) {b : ℝ}
    (h : ∀ i, ContinuousAt (fun c => val ((y i).step c)) (b - β i)) : ContinuousAt (w917990 v y β) b := by
  have bound : ∀ c c', c ≤ c' → w917990 v y β c - w917990 v y β c' ≤
      ∑ i, |val ((y i).step (c - β i)) - val ((y i).step (c' - β i))| := fun c c' hc =>
    (w225972 v _ _ fun i => (y i).anti (sub_le_sub_right hc _)).trans
      (Finset.sum_le_sum fun i _ => le_abs_self _)
  have lim := tendsto_finsetSum Finset.univ fun i _ => (((h i).tendsto.comp
    ((continuous_sub_right (β i)).tendsto b)).sub_const (val ((y i).step (b - β i)))).abs
  simp only [sub_self, abs_zero, Finset.sum_const_zero] at lim
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun c => ?_) lim)
  rw [Real.dist_eq]
  rcases le_total c b with hc | hc
  · rw [abs_of_nonneg (sub_nonneg.2 (w168976 v y β hc))]
    exact bound c b hc
  · rw [abs_of_nonpos (sub_nonpos.2 (w168976 v y β hc)), neg_sub]
    exact (bound b c hc).trans_eq (Finset.sum_congr rfl fun i _ => abs_sub_comm _ _)

variable [DecidableEq ρ]

omit [Fintype ρ] [Fintype κ] in
theorem w060065 (v : Matrix ρ κ ℤ) : w803745 (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) :=
  fun j => ⟨.inr j, fun _ => Matrix.one_apply⟩

omit [Fintype κ] in
theorem w807931 (hm : M.v296260 = 1) (v : Matrix ρ κ ℤ) {y : κ ⊕ ρ → M.F} (hy : ∀ j, y (.inr j) = 0)
    (β : κ → ℝ) (φ b : ℝ) : w917990 (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => φ) b =
      if b ≤ φ then (Fintype.card ρ : ℝ) else w917990 v (fun i => y (.inl i)) β b := by
  simp only [w917990, w198511, hy, Sum.elim_inl, Sum.elim_inr, w560912.w767154, sub_nonpos]
  split_ifs
  · rw [show w104239 (1 : Matrix ρ ρ ℤ) (fun _ => ⊤) = ⊤ from w581486 fun j => ⟨j, fun _ => Matrix.one_apply⟩,
      sup_top_eq, w322504.w038050, hm, mul_one]
  · rw [show w104239 (1 : Matrix ρ ρ ℤ) (fun _ => ⊥) = ⊥ from w160644 _, sup_bot_eq]

theorem w561746 (hm : M.v296260 = 1) (v : Matrix ρ κ ℤ) {y : κ ⊕ ρ → M.F} (hy : ∀ j, y (.inr j) = 0)
    (β : κ → ℝ) (a b : ℝ) : ∫ t in a..b, w917990 v (fun i => y (.inl i)) β t = (b - a) * Fintype.card ρ -
      (w083718 (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => b) -
        w083718 (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => a)) := by
  wlog hab : a ≤ b generalizing a b
  · rw [intervalIntegral.integral_symm, this b a (not_le.1 hab).le]
    ring
  have int : ∀ φ : ℝ, Integrable (w704412 (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => φ)) := fun φ =>
    w619263 hm (w060065 v) y _ ▸ w560912.w038903 _
  have diff : ∀ t, w704412 (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => b) t -
      w704412 (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => a) t =
      (Ioc a b).indicator (fun t => Fintype.card ρ - w917990 v (fun i => y (.inl i)) β t) t := fun t => by
    refine (sub_sub_sub_cancel_right _ _ _).trans ?_
    change w917990 _ _ _ t - w917990 _ _ _ t = _
    rw [w807931 hm v hy, w807931 hm v hy]
    rcases le_or_gt t a with h₁ | h₁
    · simp [h₁, h₁.trans hab, h₁.not_gt]
    · by_cases h₂ : t ≤ b <;> simp [h₁, h₁.not_ge, h₂]
  rw [w083718, w083718, ← integral_sub (int b) (int a)]
  simp only [diff]
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_sub intervalIntegrable_const (w168976 _ _ _).intervalIntegrable]
  simp

end w357961.w081155
