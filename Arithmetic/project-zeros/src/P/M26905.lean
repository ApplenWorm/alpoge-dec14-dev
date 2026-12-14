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

theorem w818837 (h : w032032 x R) {a : ℝ} (ha : a ≤ -R) : x.step a = ⊤ := by
  simpa [h.1] using x.anti ha

theorem w124723 (h : w032032 x R) (hR : R ≤ R') : w032032 x R' :=
  ⟨h.w818837 (by linarith), fun a ha => h.2 a (by linarith)⟩

theorem v479103 (h : w032032 x R) (hm : v296260 L = 1) : 0 ≤ R := by
  by_contra! hR
  have : v296260 L = 0 := by rw [v296260, ← h.1, h.2 (-R) (by linarith), w694147.val_bot]
  linarith

theorem v311397 (A : ℝ≥0) (x : w560912 L) : w032032 (x.v311397 A) A := by
  refine ⟨by simp [w664324], fun a ha => ?_⟩
  simp [w664324, not_le.2 ha, show ¬a ≤ -A by linarith [A.coe_nonneg]]

theorem w984114 (hx : w032032 x R) (hy : w032032 y R) : w032032 (x ⊞₂ y) (2 * R) := by
  simp only [w032032, w541394, w358225]
  refine ⟨eq_top_iff.2 (le_iInf₂ fun c hc => ?_), fun c hc => eq_bot_iff.2 ?_⟩
  · have e := hy.w818837 (a := c + R) (by linarith [mem_Iio.1 hc])
    exact le_iSup_of_le (-R) (by simp [hx.1, e])
  · obtain ⟨c', h1, h2⟩ := exists_between hc
    refine (iInf₂_le c' h2).trans (iSup_le fun a => ?_)
    rcases le_or_gt a R with ha | ha
    · rw [hy.2 (c' - a) (by linarith), inf_bot_eq]
    · rw [hx.2 a ha, bot_inf_eq]

private theorem w580999 {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : a ≤ 0 + δ * ⌈(a - 0) / δ⌉ := by
  simpa using (div_le_iff₀' hδ).1 (Int.le_ceil (a / δ))

private theorem w386405 {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : 0 + δ * ⌈(a - 0) / δ⌉ < a + δ := by
  have := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one (a / δ)) hδ
  rw [mul_add, mul_div_cancel₀ _ hδ.ne', mul_one] at this
  simpa using this

theorem _root_.w357961.w080701.w299680 {δ : ℝ} (hδ : 0 < δ) (x : w560912 L) (a : ℝ) :
    (x.v189190 δ 0 hδ).step a ≤ x.step a :=
  x.anti (w580999 hδ a)

theorem v189190 (h : w032032 x R) {δ : ℝ} (hδ : 0 < δ) : w032032 (x.v189190 δ 0 hδ) (R + δ) := by
  simp only [w032032, w722726]
  exact ⟨h.w818837 (by linarith [w386405 hδ (-(R + δ))]),
    fun a ha => h.2 _ (by linarith [w580999 hδ a])⟩

theorem w375817 (h : w032032 x R) {δ : ℝ} (hδ : 0 < δ) :
    (range (x.v189190 δ 0 hδ).step).Finite := by
  refine (((finite_Icc ⌊-R / δ⌋ ⌈R / δ⌉).image fun k : ℤ => x.step (0 + δ * k)).insert ⊤).insert ⊥
    |>.subset ?_
  rintro _ ⟨a, rfl⟩
  rw [w722726]
  by_cases h1 : 0 + δ * ⌈(a - 0) / δ⌉ ≤ -R
  · exact .inr (.inl (h.w818837 h1))
  by_cases h2 : R < 0 + δ * ⌈(a - 0) / δ⌉
  · exact .inl (h.2 _ h2)
  refine .inr (.inr ⟨_, ⟨Int.floor_le_iff.2 ?_, Int.le_ceil_iff.2 ?_⟩, rfl⟩)
  · have := (div_lt_iff₀ hδ).2 (by linarith : -R < ⌈(a - 0) / δ⌉ * δ)
    linarith
  · have := (le_div_iff₀ hδ).2 (by linarith : ⌈(a - 0) / δ⌉ * δ ≤ R)
    linarith

theorem w649972 (h : w032032 x R) (hR : 0 ≤ R) (S : L) :
    w530770 x (v777704 S) = (∫ a in -R..R, val (x.step a ⊓ S)) - R * val S := by
  rw [w727992 hR h.1 h.2, w489059]
  simp only [w229852]
  ring

end w032032

variable {L : Type*} [w694147 L]

theorem w478786 (x : w560912 L) (S : L) (a b : ℝ) :
    IntervalIntegrable (fun c => val (x.step c ⊓ S)) volume a b :=
  Antitone.intervalIntegrable fun _ _ h => w919496.w543731 (inf_le_inf_right S (x.anti h))

theorem w881596 (x : w560912 L) (a b : ℝ) :
    IntervalIntegrable (fun c => val (x.step c)) volume a b :=
  Antitone.intervalIntegrable fun _ _ h => w919496.w543731 (x.anti h)

theorem w901970 {x x' y y' : w560912 L} (hx : ∀ a, x.step a ≤ x'.step a)
    (hy : ∀ a, y.step a ≤ y'.step a) (c : ℝ) : (x ⊞₂ y).step c ≤ (x' ⊞₂ y').step c := by
  simp only [w541394, w358225]
  exact iInf₂_mono fun _ _ => iSup_mono fun a => inf_le_inf (hx a) (hy _)

theorem w729323 {x y : w560912 L} {R : ℝ} (hm : v296260 L = 1) (hR : 0 ≤ R)
    (hx : w032032 x R) (hy : w032032 y R) :
    ∫ a in -R..R, (val (y.step a) - val (x.step a)) ≤ dist y x := by
  have hn : w225675 (v777704 (⊤ : L)) ≤ 1 := by
    nlinarith [(dist_nonneg : 0 ≤ w225675 (v777704 (⊤ : L))), (w626534 (⊤ : L)).trans hm]
  have key := w000746 (v777704 (⊤ : L)) y x
  rw [w044525, w044525 _ x, hy.w649972 hR, hx.w649972 hR] at key
  simp only [inf_top_eq] at key
  rw [intervalIntegral.integral_sub (w881596 y _ _)
    (w881596 x _ _)]
  nlinarith [mul_le_mul_of_nonneg_right hn (dist_nonneg (x := y) (y := x))]

theorem w805022 (x : w560912 L) : Tendsto (fun n : ℕ => x.v311397 n) atTop (𝓝 x) := by
  refine tendsto_iff_dist_tendsto_zero.2 ?_
  have h2 : Tendsto (fun n : ℕ => dist x (x.v311397 n) ^ 2) atTop (𝓝 0) := by
    simp only [w387374, NNReal.coe_natCast]
    have hb (n : ℕ) (a : ℝ) : ‖max (|a| - n) 0 ^ 2‖ ≤ a ^ 2 := by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs a]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by simp) (abs_nonneg a)) 2
    have hl (a : ℝ) : Tendsto (fun n : ℕ => max (|a| - n) 0 ^ 2) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop ⌈|a|⌉₊).mono fun n hn => ?_)
      simp [max_eq_right (sub_nonpos.2 (Nat.ceil_le.1 hn))]
    simpa using tendsto_integral_of_dominated_convergence (fun a => a ^ 2)
      (fun n => (by fun_prop : Continuous fun a : ℝ => max (|a| - n) 0 ^ 2).aestronglyMeasurable)
      (w292617 x).integrable_sq (fun n => ae_of_all _ (hb n)) (ae_of_all _ hl)
  simpa [dist_comm x, Real.sqrt_sq_eq_abs] using h2.sqrt

theorem w862150 {X : Type*} [MetricSpace X] [w903466 X] (x : X) : Continuous (w530770 x) := by
  unfold w903466.w530770 w903466.w225675
  fun_prop

private theorem w366985 (x : w560912 L) (a : ℝ) :
    w530770 (v777704 (x.step a)) x = ∫ s, (Ici a).indicator (fun s => s) s ∂x.v008408 := by
  rw [w315221, w494806, integral_map (by fun_prop) (Measurable.ite
    (measurableSet_le measurable_const measurable_fst) measurable_snd
    measurable_const).aestronglyMeasurable]
  simp [indicator]

theorem w365580 (x : w560912 L) (a : ℝ) :
    a * val (x.step a) ≤ w530770 (v777704 (x.step a)) x := by
  rw [w366985, ← w212221, mul_comm, ← smul_eq_mul,
    ← integral_indicator_const a measurableSet_Ici]
  exact integral_mono ((integrable_const a).indicator measurableSet_Ici)
    (((w292617 x).integrable one_le_two).indicator measurableSet_Ici)
    fun s => indicator_le_indicator' fun hs => hs

theorem w595665 (x : w560912 L) (a : ℝ) :
    w530770 (v777704 ⊤) x - w530770 (v777704 (x.step a)) x ≤ a * (v296260 L - val (x.step a)) := by
  have hi := (w292617 x).integrable one_le_two
  rw [w226703, w120078, one_mul, v463997, w366985,
    ← integral_sub hi (hi.indicator measurableSet_Ici), ← w600026, mul_comm, ← smul_eq_mul,
    ← integral_indicator_const a measurableSet_Iio]
  refine integral_mono (hi.sub (hi.indicator measurableSet_Ici))
    ((integrable_const a).indicator measurableSet_Iio) fun s => ?_
  by_cases h : a ≤ s
  · simp [indicator, h, not_lt.2 h]
  · simp [indicator, h, (not_le.1 h).le, not_le.1 h]

end w357961.w080701
