module

public import P.M26432
public import P.M17602

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w860702
open w903466 w919496 w560912
variable {L L' : Type*} [w694147 L] [w694147 L']

private theorem w728865 {x y : w560912 L} {x' y' : w560912 L'} {R δ : ℝ} (hx : x.v804745 R) (hy : y.v804745 R)
    (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ) {r : ℝ} (hr : 0 < r) :
    w282760 x y r ≤ w282760 x' y' r + (Ioc 0 (2 * R)).indicator (fun _ => 2 * R * δ) r := by
  have high : ∀ a, R < a → rel (x.step a) (y.step (a - r)) = 0 := fun a ha => w644840 ((hx.high a ha).trans_le bot_le)
  have low : ∀ a, a - r ≤ -R → rel (x.step a) (y.step (a - r)) = 0 := fun a ha =>
    w644840 (le_top.trans_eq (hy.low _ ha).symm)
  rcases le_or_gt r (2 * R) with h₂ | h₂
  · have int : Integrable ((Ioc (-R) R).indicator fun _ : ℝ => δ) :=
      (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
    have val : ∫ a, (Ioc (-R) R).indicator (fun _ : ℝ => δ) a = 2 * R * δ := by
      rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
      ring
    rw [indicator_of_mem (show r ∈ Ioc 0 (2 * R) from ⟨hr, h₂⟩), ← val, w282760, w282760,
      ← integral_add (w170618 x' y' r hr.le) int]
    refine integral_mono (w170618 x y r hr.le) ((w170618 x' y' r hr.le).add int) fun a => ?_
    by_cases ha : a ∈ Ioc (-R) R
    · simpa only [indicator_of_mem ha] using h a (a - r)
    · have zero : rel (x.step a) (y.step (a - r)) = 0 := by
        rcases not_and_or.1 ha with h' | h'
        exacts [low a (by linarith [not_lt.1 h']), high a (not_le.1 h')]
      simpa only [indicator_of_notMem ha, add_zero, zero] using w858848 _ _
  · rw [indicator_of_notMem (fun h' => h₂.not_ge h'.2), add_zero]
    refine integral_mono (w170618 x y r hr.le) (w170618 x' y' r hr.le) fun a => ?_
    have zero : rel (x.step a) (y.step (a - r)) = 0 := (lt_or_ge R a).elim (high a) fun h' => low a (by linarith)
    simpa only [zero] using w858848 _ _

private theorem w655465 {x y : w560912 L} {x' y' : w560912 L'} {R δ : ℝ} (hR : 0 ≤ R) (hx : x.v804745 R)
    (hy : y.v804745 R) (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ) :
    ∫ r in Ioi 0, w282760 x y r ≤ (∫ r in Ioi 0, w282760 x' y' r) + 4 * R ^ 2 * δ := by
  have int : IntegrableOn ((Ioc 0 (2 * R)).indicator fun _ : ℝ => 2 * R * δ) (Ioi 0) :=
    ((integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc).integrableOn
  have val : ∫ r in Ioi 0, (Ioc 0 (2 * R)).indicator (fun _ : ℝ => 2 * R * δ) r = 4 * R ^ 2 * δ := by
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self, setIntegral_const,
      Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
    ring
  rw [← val, ← integral_add (w119537 x' y') int]
  exact setIntegral_mono_on (w119537 x y) ((w119537 x' y').add int) measurableSet_Ioi
    fun r hr => w728865 hx hy h hr

private theorem w214442 (x y : w560912 L) :
    dist x y ^ 2 = 2 * ((∫ r in Ioi 0, w282760 x y r) + ∫ r in Ioi 0, w282760 y x r) := by
  have nonneg : ∀ x y : w560912 L, 0 ≤ ∫ r in Ioi 0, w282760 x y r := fun x y =>
    integral_nonneg fun r => integral_nonneg fun a => w858848 _ _
  rw [w299754, integral_add (w119537 x y) (w119537 y x),
    Real.sq_sqrt (by linarith [nonneg x y, nonneg y x])]

theorem w160574 {x y : w560912 L} {x' y' : w560912 L'} {R δ : ℝ} (hR : 0 ≤ R) (hx : x.v804745 R)
    (hy : y.v804745 R) (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ)
    (h' : ∀ a b, rel (y.step a) (x.step b) ≤ rel (y'.step a) (x'.step b) + δ) :
    dist x y ^ 2 ≤ dist x' y' ^ 2 + 16 * R ^ 2 * δ := by
  rw [w214442, w214442]
  linarith [w655465 hR hx hy h, w655465 hR hy hx h']

theorem w586418 (O S T : L) : rel S T ≤ rel (w255355 O ⊤ S) (w255355 O ⊤ T) + val O := by
  have e : rel (w255355 O ⊤ S) (w255355 O ⊤ T) = rel (S ⊔ O) (T ⊔ O) := by
    change val (S ⊓ ⊤ ⊔ O) - val O - (val ((S ⊓ ⊤ ⊔ O) ⊓ (T ⊓ ⊤ ⊔ O)) - val O) = _
    rw [inf_top_eq, inf_top_eq, rel]
    ring
  have h₁ := w668624 S (T ⊔ O) T
  have h₂ := w473026 (le_sup_left : S ≤ S ⊔ O) (T ⊔ O)
  have h₃ := w055940 T O T
  have h₄ := w694147.w919790 (O ⊓ T)
  rw [w644840 le_rfl, zero_add] at h₃
  rw [e]
  linarith [show rel O T = val O - val (O ⊓ T) from rfl]

theorem w137764 (x y : w560912 L) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : L, val O ≤ δ →
    dist x y ≤ dist (v163401 O ⊤ x) (v163401 O ⊤ y) + ε := by
  have w305471 : ∀ z : w560912 L, ∀ᶠ R : ℝ≥0 in atTop, dist (v311397 R z) z < ε / 5 := fun z =>
    Metric.tendsto_nhds.1 (w805022 z) _ (by positivity)
  obtain ⟨R, hx, hy⟩ := ((w305471 x).and (w305471 y)).exists
  refine ⟨(ε / 5) ^ 2 / (16 * R ^ 2 + 1), by positivity, fun O hO => ?_⟩
  have small : 16 * (R : ℝ) ^ 2 * val O ≤ (ε / 5) ^ 2 := by
    rw [le_div_iff₀ (by positivity)] at hO
    nlinarith [w694147.w919790 O]
  have sq := w160574 (x' := v163401 O ⊤ (v311397 R x)) (y' := v163401 O ⊤ (v311397 R y)) R.coe_nonneg
    (w750666 x R) (w750666 y R) (fun _ _ => w586418 O _ _) fun _ _ => w586418 O _ _
  have bounded : dist (v311397 R x) (v311397 R y) ≤ dist (v163401 O ⊤ (v311397 R x)) (v163401 O ⊤ (v311397 R y)) + ε / 5 := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have := mul_nonneg (dist_nonneg (x := v163401 O ⊤ (v311397 R x)) (y := v163401 O ⊤ (v311397 R y))) hε.le
    linarith [add_sq (dist (v163401 O ⊤ (v311397 R x)) (v163401 O ⊤ (v311397 R y))) (ε / 5)]
  have w994276 : ∀ z z' : w560912 L, dist (v163401 O ⊤ z) (v163401 O ⊤ z') ≤ dist z z' := fun z z' => by
    simpa using (w849514 O ⊤).dist_le_mul z z'
  have h₁ := dist_triangle4 x (v311397 R x) (v311397 R y) y
  have h₂ := dist_triangle4 (v163401 O ⊤ (v311397 R x)) (v163401 O ⊤ x) (v163401 O ⊤ y) (v163401 O ⊤ (v311397 R y))
  have h₃ := w994276 y (v311397 R y)
  rw [dist_comm x (v311397 R x)] at h₁
  rw [dist_comm y (v311397 R y)] at h₃
  linarith [w994276 (v311397 R x) x]

theorem w169560 {X Y : Type*} [MetricSpace X] [w903466 X] [v767560 X] [MetricSpace Y] [w903466 Y]
    [v767560 Y] {f : X → Y} (hf : ∀ x y, dist (f x) (f y) ≤ dist x y) (hs : ∀ (a : ℝ≥0) x, f (a • x) = a • f x)
    (x y : X) : dist (f (x ⊞₂ y)) (f x ⊞₂ f y) ^ 2 ≤ dist x y ^ 2 - dist (f x) (f y) ^ 2 := by
  have w755921 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h₁ := (hf _ _).trans_eq ((dist_comm _ _).trans (v767560.w525881 x y w755921))
  have h₂ := (hf _ _).trans_eq (v767560.w038080 x y w755921)
  have cn := v767560.w283495 (f x) (f y) (f (v767560.w281695 x y (1 / 2)))
  have s₁ := pow_le_pow_left₀ dist_nonneg h₁ 2
  have s₂ := pow_le_pow_left₀ dist_nonneg h₂ 2
  rw [box, box, hs, w903466.v039638, v767560.mid, NNReal.coe_ofNat]
  nlinarith

end w357961.w860702
