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

private theorem w025857 {x y : w560912 L} {x' y' : w560912 L'} {R δ : ℝ} (hx : x.v804745 R) (hy : y.v804745 R)
    (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ) {r : ℝ} (hr : 0 < r) :
    w282760 x y r ≤ w282760 x' y' r + (Ioc 0 (2 * R)).indicator (fun _ => 2 * R * δ) r := by
  have out : ∀ a, a ∉ Ioc (-R) R → x.step a ≤ y.step (a - r) := fun a ha => by
    rcases le_or_gt a (-R) with h₁ | h₁
    · rw [hy.low (a - r) (by linarith)]
      exact le_top
    · rw [hx.high a (not_le.1 fun h₂ => ha ⟨h₁, h₂⟩)]
      exact bot_le
  rcases le_or_gt r (2 * R) with hr' | hr'
  · rw [indicator_of_mem (mem_Ioc.2 ⟨hr, hr'⟩)]
    have hi : Integrable ((Ioc (-R) R).indicator fun _ : ℝ => δ) :=
      (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
    calc w282760 x y r ≤ ∫ a, (rel (x'.step a) (y'.step (a - r)) + (Ioc (-R) R).indicator (fun _ => δ) a) := by
          refine integral_mono_of_nonneg (.of_forall fun a => w858848 _ _)
            ((w170618 x' y' r hr.le).add hi) (.of_forall fun a => ?_)
          dsimp only
          by_cases ha : a ∈ Ioc (-R) R
          · rw [indicator_of_mem ha]
            exact h a (a - r)
          · rw [indicator_of_notMem ha, add_zero, w644840 (out a ha)]
            exact w858848 _ _
      _ = w282760 x' y' r + 2 * R * δ := by
          rw [integral_add (w170618 x' y' r hr.le) hi,
            integral_indicator_const _ measurableSet_Ioc,
            Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
          unfold w560912.w282760
          ring
  · rw [indicator_of_notMem fun h' => h'.2.not_gt hr', add_zero]
    have z : w282760 x y r = 0 := integral_eq_zero_of_ae (.of_forall fun a => w644840 (by
      by_cases ha : a ∈ Ioc (-R) R
      · rw [hy.low (a - r) (by linarith [ha.2])]
        exact le_top
      · exact out a ha))
    rw [z]
    exact w916921 _ _ _

private theorem w655465 {x y : w560912 L} {x' y' : w560912 L'} {R δ : ℝ} (hR : 0 ≤ R) (hx : x.v804745 R)
    (hy : y.v804745 R) (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ) :
    ∫ r in Ioi 0, w282760 x y r ≤ (∫ r in Ioi 0, w282760 x' y' r) + 4 * R ^ 2 * δ := by
  have hi : Integrable ((Ioc 0 (2 * R)).indicator fun _ : ℝ => 2 * R * δ) :=
    (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
  calc ∫ r in Ioi 0, w282760 x y r
      ≤ ∫ r in Ioi 0, (w282760 x' y' r + (Ioc 0 (2 * R)).indicator (fun _ => 2 * R * δ) r) :=
        setIntegral_mono_on (w119537 x y) ((w119537 x' y').add hi.integrableOn)
          measurableSet_Ioi fun r hr => w025857 hx hy h (mem_Ioi.1 hr)
    _ = (∫ r in Ioi 0, w282760 x' y' r) + 4 * R ^ 2 * δ := by
        rw [integral_add (w119537 x' y') hi.integrableOn,
          integral_indicator_const _ measurableSet_Ioc,
          measureReal_restrict_apply measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Ioi_self,
          Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
        ring

private theorem w214442 {M : Type*} [w694147 M] (x y : w560912 M) :
    dist x y ^ 2 = 2 * ((∫ r in Ioi 0, w282760 x y r) + ∫ r in Ioi 0, w282760 y x r) := by
  rw [w299754, Real.sq_sqrt (mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Ioi fun r _ =>
    add_nonneg (w916921 _ _ _) (w916921 _ _ _))),
    integral_add (w119537 x y) (w119537 y x)]

theorem w160574 {x y : w560912 L} {x' y' : w560912 L'} {R δ : ℝ} (hR : 0 ≤ R) (hx : x.v804745 R)
    (hy : y.v804745 R) (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ)
    (h' : ∀ a b, rel (y.step a) (x.step b) ≤ rel (y'.step a) (x'.step b) + δ) :
    dist x y ^ 2 ≤ dist x' y' ^ 2 + 16 * R ^ 2 * δ := by
  rw [w214442, w214442]
  linarith [w655465 hR hx hy h, w655465 hR hy hx h']

theorem w586418 (O S T : L) : rel S T ≤ rel (w255355 O ⊤ S) (w255355 O ⊤ T) + val O := by
  have e : rel (w255355 O ⊤ S) (w255355 O ⊤ T) = val (S ⊓ ⊤ ⊔ O) - val ((S ⊓ ⊤ ⊔ O) ⊓ (T ⊓ ⊤ ⊔ O)) := by
    rw [w919496.rel, w694147.w044361, w694147.w044361, sub_sub_sub_cancel_right]; rfl
  have k := w759258 (S ⊔ O) (T ⊔ O)
  rw [w919496.rel] at k
  rw [e, inf_top_eq, inf_top_eq, w759258 S T]
  have m₁ : val (S ⊔ T) ≤ val (S ⊔ O ⊔ (T ⊔ O)) :=
    w919496.w472769 (sup_le_sup le_sup_left le_sup_left)
  linarith [w919496.w391512 T O, w694147.w919790 (T ⊓ O)]

theorem w137764 (x y : w560912 L) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : L, val O ≤ δ →
    dist x y ≤ dist (v163401 O ⊤ x) (v163401 O ⊤ y) + ε := by
  obtain ⟨n, hxn, w286368⟩ : ∃ n : ℕ, dist x (x.v311397 n) < ε / 8 ∧ dist y (y.v311397 n) < ε / 8 :=
    (((w829514 x).eventually (gt_mem_nhds (by positivity))).and
      ((w829514 y).eventually (gt_mem_nhds (by positivity)))).exists
  set R : ℝ := ((n : ℝ≥0) : ℝ) with w726349
  have hR : 0 ≤ R := NNReal.coe_nonneg _
  set η : ℝ := ε / (16 * (R + 1)) with hη
  refine ⟨η ^ 2, by positivity, fun O hO => ?_⟩
  have key := w160574 (x' := v163401 O ⊤ (x.v311397 n)) (y' := v163401 O ⊤ (y.v311397 n)) hR
    (w750666 x n) (w750666 y n) (fun a b => w586418 O _ _)
    (fun a b => w586418 O _ _)
  have w362179 : R * η ≤ ε / 16 := by
    rw [hη, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have small : 16 * R ^ 2 * val O ≤ (ε / 4) ^ 2 := by
    nlinarith [pow_le_pow_left₀ (by positivity) w362179 2, mul_le_mul_of_nonneg_left hO (sq_nonneg R)]
  have hc : dist (x.v311397 n) (y.v311397 n) ≤ dist (v163401 O ⊤ (x.v311397 n)) (v163401 O ⊤ (y.v311397 n)) + ε / 4 := by
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    nlinarith [mul_nonneg (dist_nonneg (x := v163401 O ⊤ (x.v311397 n)) (y := v163401 O ⊤ (y.v311397 n))) hε.le]
  have lx : dist (v163401 O ⊤ x) (v163401 O ⊤ (x.v311397 n)) ≤ dist x (x.v311397 n) := by
    simpa using (w849514 O ⊤).dist_le_mul x (x.v311397 n)
  have ly : dist (v163401 O ⊤ y) (v163401 O ⊤ (y.v311397 n)) ≤ dist y (y.v311397 n) := by
    simpa using (w849514 O ⊤).dist_le_mul y (y.v311397 n)
  linarith [dist_triangle4 x (x.v311397 n) (y.v311397 n) y, dist_comm y (y.v311397 n),
    dist_triangle4 (v163401 O ⊤ (x.v311397 n)) (v163401 O ⊤ x) (v163401 O ⊤ y) (v163401 O ⊤ (y.v311397 n)),
    dist_comm (v163401 O ⊤ (x.v311397 n)) (v163401 O ⊤ x)]

theorem w169560 {X Y : Type*} [MetricSpace X] [w903466 X] [v767560 X] [MetricSpace Y] [w903466 Y]
    [v767560 Y] {f : X → Y} (hf : ∀ x y, dist (f x) (f y) ≤ dist x y) (hs : ∀ (a : ℝ≥0) x, f (a • x) = a • f x)
    (x y : X) : dist (f (x ⊞₂ y)) (f x ⊞₂ f y) ^ 2 ≤ dist x y ^ 2 - dist (f x) (f y) ^ 2 := by
  have w755921 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hx : dist (f (v767560.mid x y)) (f x) ≤ dist x y / 2 := (hf _ _).trans (le_of_eq (by
    rw [dist_comm, v767560.mid, v767560.w525881 x y w755921]; ring))
  have hy : dist (f (v767560.mid x y)) (f y) ≤ dist x y / 2 := (hf _ _).trans (le_of_eq (by
    rw [v767560.mid, v767560.w038080 x y w755921]; ring))
  have cn := v767560.w283495 (f x) (f y) (f (v767560.mid x y))
  have e : f (x ⊞₂ y) = (2 : ℝ≥0) • f (v767560.mid x y) := hs 2 _
  rw [e, show f x ⊞₂ f y = (2 : ℝ≥0) • v767560.mid (f x) (f y) from rfl, w903466.w889043]
  push_cast
  nlinarith [pow_le_pow_left₀ dist_nonneg hx 2, pow_le_pow_left₀ dist_nonneg hy 2]

end w357961.w860702
