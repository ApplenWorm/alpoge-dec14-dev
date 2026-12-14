module

public import P.M47483
public import P.M71103
public import P.M50206

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 w560912

namespace w032032
variable {L : Type*} [w694147 L] {x y : w560912 L} {R R' : ℝ}

theorem w818837 (h : w032032 x R) {a : ℝ} (ha : a ≤ -R) : x.step a = ⊤ := top_le_iff.1 (h.1 ▸ x.anti ha)

theorem w124723 (h : w032032 x R) (hR : R ≤ R') : w032032 x R' :=
  ⟨h.w818837 (neg_le_neg hR), fun a ha => h.2 a (hR.trans_lt ha)⟩

theorem v479103 (h : w032032 x R) (hm : v296260 L = 1) : 0 ≤ R := by
  by_contra! hR
  have h₁ : (⊤ : L) = ⊥ := h.1.symm.trans (h.2 (-R) (by linarith))
  rw [v296260, h₁, w694147.val_bot] at hm
  exact zero_ne_one hm

theorem v311397 (A : ℝ≥0) (x : w560912 L) : w032032 (x.v311397 A) A :=
  ⟨by simp [w664324], fun a ha => by
    have : ¬ a ≤ -(A : ℝ) := by linarith [A.coe_nonneg]
    simp [w664324, this, ha.not_ge]⟩

theorem w984114 (hx : w032032 x R) (hy : w032032 y R) : w032032 (x ⊞₂ y) (2 * R) := by
  refine ⟨?_, fun c hc => ?_⟩
  · rw [w823686, eq_top_iff]
    refine le_iInf₂ fun c' hc' => le_iSup_of_le (-R) ?_
    rw [hx.1, hy.w818837 (by linarith [mem_Iio.1 hc']), inf_idem]
  · obtain ⟨c', h₁, h₂⟩ := exists_between hc
    rw [w823686, eq_bot_iff]
    refine iInf₂_le_of_le c' h₂ (iSup_le fun a => ?_)
    rcases lt_or_ge R a with h | h
    · rw [hx.2 a h, bot_inf_eq]
    · rw [hy.2 (c' - a) (by linarith), inf_bot_eq]

private theorem w580999 {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : a ≤ 0 + δ * ⌈(a - 0) / δ⌉ := by
  rw [zero_add, sub_zero, mul_comm, ← div_le_iff₀ hδ]
  exact Int.le_ceil _

theorem _root_.w357961.w080701.w299680 {δ : ℝ} (hδ : 0 < δ) (x : w560912 L) (a : ℝ) :
    (x.v189190 δ 0 hδ).step a ≤ x.step a := x.anti (w580999 hδ a)

theorem v189190 (h : w032032 x R) {δ : ℝ} (hδ : 0 < δ) : w032032 (x.v189190 δ 0 hδ) (R + δ) := by
  refine ⟨h.w818837 ?_, fun a ha => le_bot_iff.1 ((w299680 hδ x a).trans (h.2 a (by linarith)).le)⟩
  have h₁ := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one ((-(R + δ) - 0) / δ)) hδ
  rw [mul_add, mul_div_cancel₀ _ hδ.ne'] at h₁
  linarith

theorem w375817 (h : w032032 x R) {δ : ℝ} (hδ : 0 < δ) : (range (x.v189190 δ 0 hδ).step).Finite := by
  refine ((((finite_Icc ⌈-R / δ⌉ ⌊R / δ⌋).image fun k : ℤ => x.step (0 + δ * k)).insert ⊤).insert ⊥).subset ?_
  rintro _ ⟨a, rfl⟩
  rw [w722726]
  generalize ⌈(a - 0) / δ⌉ = k
  rcases lt_or_ge k ⌈-R / δ⌉ with h₁ | h₁
  · rw [Int.lt_ceil, lt_div_iff₀ hδ] at h₁
    exact .inr (.inl (h.w818837 (by linarith)))
  rcases lt_or_ge ⌊R / δ⌋ k with h₂ | h₂
  · rw [Int.floor_lt, div_lt_iff₀ hδ] at h₂
    exact .inl (h.2 _ (by linarith))
  exact .inr (.inr ⟨k, ⟨h₁, h₂⟩, rfl⟩)

theorem w649972 (h : w032032 x R) (hR : 0 ≤ R) (S : L) :
    w530770 x (v777704 S) = (∫ a in -R..R, val (x.step a ⊓ S)) - R * val S := by
  simp only [w727992 hR h.1 h.2, w489059, w229852]
  ring

end w032032

variable {L : Type*} [w694147 L]

theorem w478786 (x : w560912 L) (S : L) (a b : ℝ) :
    IntervalIntegrable (fun c => val (x.step c ⊓ S)) volume a b :=
  Antitone.intervalIntegrable fun _ _ h => w919496.w472769 (inf_le_inf_right S (x.anti h))

theorem w881596 (x : w560912 L) (a b : ℝ) :
    IntervalIntegrable (fun c => val (x.step c)) volume a b :=
  Antitone.intervalIntegrable fun _ _ h => w919496.w472769 (x.anti h)

theorem w901970 {x x' y y' : w560912 L} (hx : ∀ a, x.step a ≤ x'.step a) (hy : ∀ a, y.step a ≤ y'.step a) (c : ℝ) :
    (x ⊞₂ y).step c ≤ (x' ⊞₂ y').step c := by
  rw [w823686, w823686]
  exact iInf₂_mono fun _ _ => iSup_mono fun a => inf_le_inf (hx _) (hy _)

theorem w729323 {x y : w560912 L} {R : ℝ} (hm : v296260 L = 1) (hR : 0 ≤ R) (hx : w032032 x R)
    (hy : w032032 y R) : ∫ a in -R..R, (val (y.step a) - val (x.step a)) ≤ dist y x := by
  have h := w000746 (v777704 (⊤ : L)) y x
  have hn : w225675 (v777704 (⊤ : L)) = 1 := by
    rw [← sq_eq_sq₀ (w603083 _) zero_le_one, w626534, one_pow, ← hm, v296260]
  rw [hn, one_mul, w044525 _ y, w044525 _ x, hx.w649972 hR, hy.w649972 hR] at h
  simp only [inf_top_eq] at h
  rw [intervalIntegral.integral_sub (w881596 y _ _) (w881596 x _ _)]
  linarith

theorem w805022 (x : w560912 L) : Tendsto (fun n : ℕ => x.v311397 n) atTop (𝓝 x) := by
  have hsq : Tendsto (fun n : ℕ => ∫ a, (max (|a| - (n : ℝ≥0)) 0) ^ 2 ∂x.v008408) atTop (𝓝 (∫ _, (0 : ℝ) ∂x.v008408)) := by
    refine tendsto_integral_of_dominated_convergence (fun a => a ^ 2) (fun n => by fun_prop)
      (w292617 x).integrable_sq (fun n => ae_of_all _ fun a => ?_) (ae_of_all _ fun a => ?_)
    · rw [Real.norm_eq_abs, abs_sq, ← sq_abs a]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ (NNReal.coe_nonneg _)) (abs_nonneg a)) 2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |a|] with n hn
      rw [NNReal.coe_natCast, max_eq_right (sub_nonpos.2 hn)]
      simp
  simp only [← w387374, integral_zero] at hsq
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [dist_comm] using hsq.sqrt

theorem w862150 {X : Type*} [MetricSpace X] [w903466 X] (x : X) : Continuous (w530770 x) := by
  unfold w530770 w225675
  fun_prop

private theorem w737571 (x : w560912 L) {A : ℝ≥0} {a : ℝ} (h : |a| < A) : (x.v311397 A).step a = x.step a := by
  rw [abs_lt] at h
  rw [w664324, ite_eq_right h.1.not_ge, ite_eq_left h.2.le]

private theorem w851478 (y : w560912 L) {l a : ℝ} (h : l ≤ a) :
    ∫ c in l..a, val (y.step c ⊓ y.step a) = (a - l) * val (y.step a) := by
  rw [intervalIntegral.integral_congr (g := fun _ => val (y.step a)) fun c hc => ?_]
  · simp
  · rw [uIcc_of_le h] at hc
    simp only [inf_eq_right.2 (y.anti hc.2)]

theorem w365580 (x : w560912 L) (a : ℝ) : a * val (x.step a) ≤ w530770 (v777704 (x.step a)) x := by
  refine ge_of_tendsto (((w862150 _).tendsto x).comp (w805022 x)) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop |a|] with n hn
  have ha := abs_lt.1 hn
  set y := x.v311397 n
  have hy : w032032 y n := w032032.v311397 n x
  have e : x.step a = y.step a := (w737571 x (by simpa using hn)).symm
  have h₁ := w851478 y ha.1.le
  have h₂ : 0 ≤ ∫ c in a..n, val (y.step c ⊓ y.step a) :=
    intervalIntegral.integral_nonneg ha.2.le fun _ _ => w919790 _
  rw [Function.comp, w044525, e, hy.w649972 n.cast_nonneg, ← intervalIntegral.integral_add_adjacent_intervals
    (w478786 y _ _ a) (w478786 y _ a _)]
  linarith

theorem w595665 (x : w560912 L) (a : ℝ) :
    w530770 (v777704 ⊤) x - w530770 (v777704 (x.step a)) x ≤ a * (v296260 L - val (x.step a)) := by
  refine le_of_tendsto ((((w862150 _).sub (w862150 _)).tendsto x).comp (w805022 x)) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop |a|] with n hn
  have ha := abs_lt.1 hn
  set y := x.v311397 n
  have hy : w032032 y n := w032032.v311397 n x
  have e : x.step a = y.step a := (w737571 x (by simpa using hn)).symm
  have h₁ := w851478 y ha.1.le
  have h₂ : ∫ c in a..n, val (y.step c ⊓ y.step a) = ∫ c in a..n, val (y.step c ⊓ ⊤) := by
    refine intervalIntegral.integral_congr fun c hc => ?_
    rw [uIcc_of_le ha.2.le] at hc
    simp only [inf_eq_left.2 (y.anti hc.1), inf_top_eq]
  have h₃ : ∫ c in -(n : ℝ)..a, val (y.step c ⊓ ⊤) ≤ (a + n) * v296260 L := by
    simpa using intervalIntegral.integral_mono_on ha.1.le (w478786 y ⊤ _ _)
      (intervalIntegrable_const (c := v296260 L)) fun _ _ => w021539 _
  rw [Function.comp, Pi.sub_apply, w044525, w044525 _ y, e, hy.w649972 n.cast_nonneg, hy.w649972 n.cast_nonneg,
    ← intervalIntegral.integral_add_adjacent_intervals
      (w478786 y ⊤ _ a) (w478786 y ⊤ a _),
    ← intervalIntegral.integral_add_adjacent_intervals
      (w478786 y (y.step a) _ a) (w478786 y (y.step a) a _)]
  change _ - n * v296260 L - _ ≤ _
  linarith

end w357961.w080701
