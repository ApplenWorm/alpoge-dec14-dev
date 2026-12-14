module

public import P.M07945
public import P.M26220
public import P.M67128
public import P.M20194
public import P.M72055
public import P.M12300
public import P.M07097
public import P.M67832
public import P.M07785
public import P.M98400
public import P.M94734
public import P.M89781
public import P.M88122
public import P.M00188
public import P.M26432
public import P.M77897
public import P.M71103
public import P.M99878
public import P.M59505

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w950352

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

theorem w133277 {A : v746865} {u : A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : w032032 u (R / t)) : (t • u).v311397 (R : ℝ≥0) = t • u := by
  have w846707 : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  apply w560912.ext
  funext a
  rw [w560912.w664324, w560912.w927538 (ne_of_gt ht)]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    rw [div_le_iff₀ w846707, neg_mul, div_mul_cancel₀ _ w846707.ne']
    linarith
  · rfl
  · symm
    apply h2
    push_cast at c2
    exact div_lt_div_of_pos_right (by linarith) w846707

theorem w460945 {A : v746865} {x u : A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : w032032 u (R / t)) (hud : dist u x ≤ o) : dist ((t • x).v311397 (R : ℝ≥0)) (t • x) ≤ 2 * (t * o) := by
  have hxu : dist (t • x) (t • u) ≤ t * o := by
    rw [w357961.w903466.v039638, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have c1 : dist ((t • x).v311397 (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (w560912.w743507 (R : ℝ≥0)).dist_le_mul (t • x) (t • u)
    rw [w133277 ht hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have h3 := dist_triangle ((t • x).v311397 (R : ℝ≥0)) (t • u) (t • x)
  linarith [dist_comm (t • u) (t • x)]

theorem w975970 {A : v746865} {x u : A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : w032032 u (R / t)) (hud : dist u x ≤ o) :
    dist (w904492.w381057 R (t • x)) (t • x) ≤ 2 * (t * o) + 1 := by
  have hm : v296260 (A.M.Sub Unit) = 1 := w280452 A
  have w316332 : dist ((t • x).v311397 (R : ℝ≥0)) (w904492.w381057 R (t • x)) ≤ 1 := by
    have h1 := w560912.w756577 (δ := 1) (θ := 0) one_pos ((t • x).v311397 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 := w460945 ht hu hud
  have h3 := dist_triangle (w904492.w381057 R (t • x)) ((t • x).v311397 (R : ℝ≥0)) (t • x)
  linarith [dist_comm (w904492.w381057 R (t • x)) ((t • x).v311397 (R : ℝ≥0))]

theorem w916172 (w : w883580.w178017) {x u : w.A.M.F} (hx0 : x.v463997 = 0) {t : ℝ≥0} (ht : 0 < t)
    {R : ℕ} {o e G D : ℝ} (hu : w032032 u (R / t)) (hud : dist u x ≤ o) (ha : w.v090508 x G D e) :
    ∃ w454046 : w.A.M.F, w.A.w152852 w454046 ∧ w904492.w327685 w454046 (2 * R + 2) ∧ w.d.D w454046 ≤ t * D ∧
      dist w454046 (t • x) ≤ 2 + 2 * (t * e) + 4 * (t * o) := by
  have hm : v296260 (w.A.M.Sub Unit) = 1 := w280452 w.A
  obtain ⟨a, w350021, hae⟩ := ha
  have w630299 := IsRat.smul w.w727006 w350021 t
  have hc := IsRat.v311397 w.w727006 w630299 (R : ℝ≥0)
  set y := (t • a).v311397 (R : ℝ≥0) with hy
  have w332151 : |y.v463997| ≤ R := by
    have h1 := w560912.w446041 hm y
    have h2 := w560912.v804745.w847700 (w560912.w750666 (t • a) (R : ℝ≥0)) (by positivity) hm.le
    simp only [NNReal.coe_natCast] at h2
    linarith
  have hc' : IsRat w.d y.w219048 (2 * R) (t * D) := hc.mono (by simp only [NNReal.coe_natCast]; linarith)
    (by simp)
  obtain ⟨w454046, w795877, w447090, w669210, w004111, -⟩ :=
    IsRat.v189190 w.w727006 hc' (δ := 1) (R' := ((2 * R + 2 : ℕ) : ℝ)) one_pos (by push_cast; linarith)
  have hint : w904492.w327685 w454046 (2 * R + 2) := by
    obtain ⟨hs, hr⟩ := w447090
    refine ⟨fun a => by simpa using hs a, hr.1, ?_⟩
    simpa using hr.2 (((2 * R + 2 : ℕ) : ℝ) + 1) (by linarith)
  refine ⟨w454046, w795877, hint, w669210, ?_⟩
  have hyx : dist y (t • x) ≤ t * e + 2 * (t * o) := by
    have h1 : dist y ((t • x).v311397 (R : ℝ≥0)) ≤ dist (t • a) (t • x) :=
      by simpa using (w560912.w743507 (R : ℝ≥0)).dist_le_mul (t • a) (t • x)
    have h2 : dist (t • a) (t • x) ≤ t * e := by
      rw [w357961.w903466.v039638]
      exact mul_le_mul_of_nonneg_left hae t.2
    have h3 := w460945 ht hu hud
    linarith [dist_triangle y ((t • x).v311397 (R : ℝ≥0)) (t • x)]
  have w767979 : (t • x).v463997 = 0 := by rw [w560912.w064075, hx0, mul_zero]
  have hyc : dist y y.w219048 ≤ |y.v463997| := by
    have h1 := w560912.w633724 hm y y.w219048
    rw [w560912.w549154 hm, w560912.w432460 hm, dist_self, sub_zero] at h1
    have h2 : dist y y.w219048 ^ 2 ≤ |y.v463997| ^ 2 := by rw [h1, sq_abs]; linarith
    exact (pow_le_pow_iff_left₀ dist_nonneg (abs_nonneg _) two_ne_zero).1 h2
  have w895458 : |y.v463997| ≤ dist y (t • x) := by
    have := w560912.w869930 hm y (t • x)
    rwa [w767979, sub_zero] at this
  have := dist_triangle w454046 y.w219048 (t • x)
  have := dist_triangle y.w219048 y (t • x)
  linarith [dist_comm y y.w219048]

end w920300.w950352
