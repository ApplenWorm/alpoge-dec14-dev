import Mathlib
import P.M77943

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w160848.K

open Metric Set Module

noncomputable section

namespace w710860

open w153466

theorem w247430 (h0 : w847787) {z : ℂ} (h : 12 ≤ z.im) : w353116 z ≠ 0 := by
  intro e
  have := w493808 h0 h
  rw [e, zero_sub, norm_neg, norm_one] at this
  norm_num at this

theorem inj (h0 : w847787) {z w : ℂ} (hz : 12 < z.im) (hw : 12 < w.im) (hr : |z.re - w.re| < 2)
    (e : v113116 z = v113116 w) : z = w := by
  have cS : Convex ℝ {c : ℂ | 12 < c.im} := convex_halfSpace_im_gt 12
  have w512699 : ‖w353116 w - w353116 z‖ ≤ 1 / 10 ^ 20 * ‖w - z‖ :=
    cS.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun c => w520537 / 3 * w099071.w221971 (c / 6) ^ 2 * (v113116 c - w763186 c * w731638 c))
      (fun c hc => (w649695 h0 (show 0 < c.im by have : 12 < c.im := hc; linarith)).hasDerivWithinAt)
      (fun c hc => w028105 h0 (le_of_lt hc)) hz hw
  have w044465 := w493808 h0 hz.le
  have w857491 := w493808 h0 hw.le
  have w318803 := w247430 h0 hz.le
  have w451870 := w247430 h0 hw.le
  have w586492 : v113116 z ≠ 0 := by
    intro k
    apply w318803
    simp [w353116, k]
  have x1 : ∀ c, w099071.w221971 (c / 6) ^ 2 = Complex.exp (w520537 * c / 3) := fun c => by
    show Complex.exp (2 * Real.pi * Complex.I * (c / 6)) ^ 2 = Complex.exp (w520537 * c / 3)
    rw [← Complex.exp_nat_mul]
    congr 1
    simp only [w520537]
    push_cast
    ring
  have key : Complex.exp (w520537 * (w - z) / 3) = w353116 w / w353116 z := by
    rw [show w520537 * (w - z) / 3 = w520537 * w / 3 - w520537 * z / 3 by ring, Complex.exp_sub, ← x1, ← x1]
    simp only [w353116]
    rw [← e, mul_div_mul_left _ _ w586492]
  have w145189 : (99 / 100 : ℝ) ≤ ‖w353116 z‖ := by linarith [w496622 w044465]
  set η := w353116 w / w353116 z - 1 with hη
  have w652456 : η = (w353116 w - w353116 z) / w353116 z := by rw [hη]; field_simp
  have w305028 : ‖η‖ ≤ 1 / 2 := by
    rw [w652456, norm_div, div_le_iff₀ (by linarith)]
    have := norm_sub_le (w353116 w - 1) (w353116 z - 1)
    rw [show w353116 w - 1 - (w353116 z - 1) = w353116 w - w353116 z by ring] at this
    linarith
  have w449444 : ‖η‖ ≤ 2 / 10 ^ 20 * ‖w - z‖ := by
    rw [w652456, norm_div, div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg (w - z)]
  have w573381 : ‖Complex.log (1 + η)‖ ≤ 3 / 2 * ‖η‖ := Complex.norm_log_one_add_half_le_self w305028
  have ev : Complex.exp (Complex.log (1 + η)) = 1 + η := Complex.exp_log (by
    rw [hη, add_sub_cancel]; exact div_ne_zero w451870 w318803)
  have w012213 : Complex.exp (w520537 * (w - z) / 3) = Complex.exp (Complex.log (1 + η)) := by
    rw [key, ev, hη]; ring
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 w012213
  set v := Complex.log (1 + η)
  have w321983 : (w520537 * (w - z) / 3).im = 2 * Real.pi * (w.re - z.re) / 3 := by
    simp [w520537]
    try ring
  have w964969 : (v + n * (2 * Real.pi * Complex.I)).im = v.im + 2 * Real.pi * n := by
    simp
    try ring
  have h1 : 2 * Real.pi * (w.re - z.re) / 3 = v.im + 2 * Real.pi * n := by rw [← w321983, ← w964969, hn]
  have w678221 : |v.im| ≤ 3 / 4 := (Complex.abs_im_le_norm v).trans (by linarith)
  have w042049 := Real.pi_gt_three
  have w456038 : |(n : ℝ) - (w.re - z.re) / 3| ≤ 1 / 8 := by
    have a : |2 * Real.pi * ((n : ℝ) - (w.re - z.re) / 3)| ≤ 3 / 4 := by
      rw [show 2 * Real.pi * ((n : ℝ) - (w.re - z.re) / 3) = -v.im by linarith, abs_neg]
      exact w678221
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at a
    nlinarith [abs_nonneg ((n : ℝ) - (w.re - z.re) / 3)]
  have a1 := abs_le.1 w456038
  have a2 := abs_lt.1 hr
  have n1 : (n : ℝ) < 1 := by linarith
  have w570428 : (-1 : ℝ) < n := by linarith
  have n0 : n = 0 := by
    have : n < 1 := by exact_mod_cast n1
    have : -1 < n := by exact_mod_cast w570428
    omega
  rw [n0, Int.cast_zero, zero_mul, add_zero] at hn
  have u1 : ‖w520537 * (w - z) / 3‖ = ‖w520537‖ / 3 * ‖w - z‖ := by
    rw [norm_div, norm_mul]
    simp only [Complex.norm_ofNat]
    ring
  have w780697 : 2 * ‖w - z‖ ≤ 3 / 10 ^ 20 * ‖w - z‖ := by
    have := w239037
    have b : ‖w520537 * (w - z) / 3‖ ≤ 3 / 10 ^ 20 * ‖w - z‖ := by rw [hn]; linarith
    rw [u1] at b
    nlinarith [norm_nonneg (w - z)]
  have : ‖w - z‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (w - z)]) (norm_nonneg _)
  exact (sub_eq_zero.1 (norm_eq_zero.1 this)).symm

def w882505 (z : ℂ) : ℂ := (v113116 z)⁻¹

theorem w625088 (h0 : w847787) {z : ℂ} (hz : z ∈ w099071.v017302) (hn : v113116 z ≠ 0) :
    HasDerivAt w882505 (w520537 * w763186 z * (w731638 z * w882505 z * w882505 z / 3)) z := by
  have k := (h0.1 z hz).2.2.2.2.2.1.inv hn
  refine k.congr_deriv ?_
  simp only [w882505]
  field_simp
  try ring

theorem w385746 (h0 : w847787) (hd : w207047) {U : Set ℂ} (hU : IsOpen U) (hs : U ⊆ w099071.v017302) (hi : InjOn v113116 U)
    (hn2 : ∀ z ∈ U, v113116 z ≠ 0) (hn3 : ∀ z ∈ U, w731638 z ≠ 0) : v930451 ((w688291 U).v179057 w882505) 9 := by
  have P := w203736 h0 hd hU hs (Or.inl ⟨hi, hn3⟩)
  have w833574 : ∀ z ∈ U, HasDerivAt w882505 (w520537 * w763186 z * (w731638 z * w882505 z * w882505 z / 3)) z :=
    fun z hz => w625088 h0 (hs hz) (hn2 z hz)
  have w113318 : DifferentiableOn ℂ w882505 U := fun z hz => (w833574 z hz).differentiableAt.differentiableWithinAt
  have w451419 : (w688291 U).G ⊆ ((w688291 U).v179057 w882505).G := fun g hg => mem_insert_of_mem _ (mem_insert_of_mem _ hg)
  have u : ∀ {d : ℕ} {f : ℂ → ℝ}, w704041 (w688291 U) d f → w704041 ((w688291 U).v179057 w882505) d f :=
    fun hf => w153466.up (C := w688291 U) (D := (w688291 U).v179057 w882505) subset_rfl w451419 hf
  have w044465 : w858669 ((w688291 U).v179057 w882505) 1 w882505 := w979908.2 ⟨w704041.gen (mem_insert _ _),
    w704041.gen (mem_insert_of_mem _ (mem_insert _ _))⟩
  have w171658 : w858669 ((w688291 U).v179057 w882505) 1 w731638 := fun l => u (w042049 U l)
  refine ⟨hs, ⟨hU, ?_⟩, ?_, ?_, fun g hg => w451419 hg⟩
  · rintro g (rfl | rfl | hg)
    exacts [w249972 hU w113318, w589565 hU w113318, P.smooth.2 g hg]
  · have x1 := w755066 (C := w688291 U) (f := v113116) (by simp [w688291]) (by simp [w688291])
    exact (hd.2.2 (w688291 U) 5 2 P.smooth P.base).2.1 w882505 (fun p => v113116 p.1 * p.2 - 1) (w558430 hU w113318)
      (w989892 (v500393 x1 w243194) (w365441 2 1)) fun z hz => ⟨by simp [w882505, hn2 z hz], v113116 z, hn2 z hz,
        ((hasDerivAt_id (w882505 z)).const_mul (v113116 z) |>.sub_const 1).congr_deriv (by simp)⟩
  · have a := w878737 (D := (w688291 U).v179057 w882505) (α := 3) (fun z hz => ⟨(h0.1 z (hs hz)).1, w833574 z hz⟩)
      (w491411 (fun z => by ring) (w027886 (le_refl 3) (v500393 (v500393 (v500393 w171658 w044465) w044465) (w365441 0 (1 / 3)))))
    rintro g (rfl | rfl | hg) e
    exacts [(a e).1, (a e).2, u (P.fr g hg e)]

end w710860

end

end w160848.K
