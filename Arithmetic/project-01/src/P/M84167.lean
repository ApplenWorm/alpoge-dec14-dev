import Mathlib
import P.M90262

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.H.w101039

open Metric

theorem w657218 {u : ℂ} (hu : 0 < u.im) : w099071.w221971 u ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, w099071.w682405]
  have := Real.pi_pos
  calc Real.exp (-2 * Real.pi * u.im) < Real.exp 0 := Real.exp_lt_exp.2 (by nlinarith)
    _ = 1 := Real.exp_zero

theorem w536038 {n : ℕ} (P : w099071.w558414 n) (u : ℂ) (k : Fin n) :
    (P.β u k).re = (P.e k : ℝ) * u.re + (P.φ k (w099071.w221971 u)).re := by
  simp [w099071.w558414.β]

theorem w511360 {n : ℕ} (P : w099071.w558414 n) (u : ℂ) (k : Fin n) :
    (P.β u k).im = (P.e k : ℝ) * u.im + (P.φ k (w099071.w221971 u)).im := by
  simp [w099071.w558414.β]

theorem w232725 {n : ℕ} (P : w099071.w558414 n) {u : ℂ} (hu : 0 < u.im) (k : Fin n) :
    ‖P.φ k (w099071.w221971 u)‖ ≤ |P.B| :=
  (P.bound k _ (w657218 hu)).trans (le_abs_self _)

theorem w298000 {n : ℕ} (P : w099071.w558414 n) {u : ℂ} (hu : u ∈ w099071.R) (k : Fin n) :
    |(P.β u k).re| ≤ (∑ j, (P.e j : ℝ)) + |P.B| ∧
      (P.e k : ℝ) * u.im + P.w253539 ≤ (P.β u k).im := by
  obtain ⟨h0, h1, h2⟩ := hu
  have hpos : 0 < u.im := by linarith
  have hφ := w232725 P hpos k
  have w789554 : (P.e k : ℝ) ≤ ∑ j, (P.e j : ℝ) :=
    Finset.single_le_sum (f := fun j => (P.e j : ℝ)) (fun j _ => Nat.cast_nonneg _)
      (Finset.mem_univ k)
  have he0 : (0 : ℝ) ≤ P.e k := Nat.cast_nonneg _
  constructor
  · rw [w536038]
    have h3 := Complex.abs_re_le_norm (P.φ k (w099071.w221971 u))
    have h4 : |(P.e k : ℝ) * u.re| ≤ P.e k := by
      rw [abs_mul, abs_of_nonneg he0, abs_of_nonneg h0]
      nlinarith
    calc |(P.e k : ℝ) * u.re + (P.φ k (w099071.w221971 u)).re|
        ≤ |(P.e k : ℝ) * u.re| + |(P.φ k (w099071.w221971 u)).re| := abs_add_le _ _
      _ ≤ (∑ j, (P.e j : ℝ)) + |P.B| := by linarith
  · rw [w511360]
    have := P.w134588 k _ (w657218 hpos)
    linarith

theorem w400307 {g : Matrix (Fin 2) (Fin 2) ℤ} {z w : ℂ} (h : w099071.w626052 g z w) :
    (g 0 0 : ℝ) * z.re + g 0 1 = w.re * ((g 1 0 : ℝ) * z.re + g 1 1) - w.im * ((g 1 0 : ℝ) * z.im) ∧
      (g 0 0 : ℝ) * z.im = w.im * ((g 1 0 : ℝ) * z.re + g 1 1) + w.re * ((g 1 0 : ℝ) * z.im) := by
  have h2 := h.2
  constructor
  · have := congrArg Complex.re h2
    simp [Complex.mul_re, Complex.mul_im] at this
    linarith
  · have := congrArg Complex.im h2
    simp [Complex.mul_re, Complex.mul_im] at this
    linarith

theorem w526919 (m : ℤ) : (m : ℝ) = 0 ∨ 1 ≤ |(m : ℝ)| := by
  rcases eq_or_ne m 0 with h | h
  · left; simp [h]
  · right
    have : (1 : ℤ) ≤ |m| := Int.one_le_abs h
    rw [← Int.cast_abs]
    exact_mod_cast this

theorem w081612 (a b c d x1 w223984 w838305 y2 : ℝ)
    (w795422 : a * x1 + b = w838305 * (c * x1 + d) - y2 * (c * w223984))
    (w588651 : a * w223984 = y2 * (c * x1 + d) + w838305 * (c * w223984)) :
    y2 * ((c * x1 + d) ^ 2 + (c * w223984) ^ 2) = (a * d - b * c) * w223984 := by
  linear_combination (-(c * x1 + d)) * w588651 + (c * w223984) * w795422

theorem w544193 (A X : ℝ) (hA : 1 ≤ A) (hX : 1 ≤ X) :
    A * X + A ^ 2 * X * A ≤ 2 * A ^ 3 * X ^ 2 ∧ A * X * (A * X) + A * (A * X) ≤ 2 * A ^ 2 * X ^ 2 ∧
      A * (A * X) + X + 2 * A ^ 3 * X ^ 2 * A ≤ 4 * A ^ 4 * X ^ 2 ∧
        2 * A ^ 3 * X ^ 2 ≤ 4 * A ^ 4 * X ^ 2 ∧ A ^ 2 * X ≤ 4 * A ^ 4 * X ^ 2 ∧
          X ≤ 4 * A ^ 4 * X ^ 2 ∧ 2 * A * X ≤ 4 * A ^ 4 * X ^ 2 := by
  have w477127 : X ≤ X ^ 2 := by nlinarith
  have hA2 : A ≤ A ^ 2 := by nlinarith
  have w427030 : A ^ 2 ≤ A ^ 3 := by nlinarith
  have w205781 : A ^ 3 ≤ A ^ 4 := by nlinarith
  have hX2 : 1 ≤ X ^ 2 := by nlinarith
  have w848249 : 1 ≤ A ^ 4 := by nlinarith
  have e1 : A * X ≤ A ^ 3 * X ^ 2 := by nlinarith
  have e2 : A ^ 2 * X * A = A ^ 3 * X := by ring
  have w694113 : A ^ 3 * X ≤ A ^ 3 * X ^ 2 := by nlinarith
  have w033666 : A * X * (A * X) = A ^ 2 * X ^ 2 := by ring
  have w574061 : A * (A * X) ≤ A ^ 2 * X ^ 2 := by nlinarith
  have w727708 : A ^ 2 * X ^ 2 ≤ A ^ 4 * X ^ 2 := by nlinarith
  have w586233 : X ≤ A ^ 4 * X ^ 2 := by nlinarith
  have w734877 : 2 * A ^ 3 * X ^ 2 * A = 2 * A ^ 4 * X ^ 2 := by ring
  have w089285 : A ^ 3 * X ^ 2 ≤ A ^ 4 * X ^ 2 := by nlinarith
  have w931234 : A ^ 2 * X ≤ A ^ 4 * X ^ 2 := by nlinarith
  have w341140 : A * X ≤ A ^ 4 * X ^ 2 := by nlinarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem w091801 (a b c d x1 w223984 w838305 y2 K w253539 X A : ℝ)
    (ha : a = 0 ∨ 1 ≤ |a|) (hc : c = 0 ∨ 1 ≤ |c|) (hd : d = 0 ∨ 1 ≤ |d|)
    (hx1 : |x1| ≤ K) (hx2 : |w838305| ≤ K) (hy0 : 0 < w253539) (hy1 : w253539 ≤ w223984) (hy2 : w253539 ≤ y2)
    (hN : 0 < a * d - b * c) (hNX : a * d - b * c ≤ X) (hX : 1 ≤ X)
    (hA1 : 1 ≤ A) (hKA : K ≤ A) (hyA : w253539⁻¹ ≤ A)
    (w795422 : a * x1 + b = w838305 * (c * x1 + d) - y2 * (c * w223984))
    (w588651 : a * w223984 = y2 * (c * x1 + d) + w838305 * (c * w223984)) :
    |a| ≤ 4 * A ^ 4 * X ^ 2 ∧ |b| ≤ 4 * A ^ 4 * X ^ 2 ∧ |c| ≤ 4 * A ^ 4 * X ^ 2 ∧
      |d| ≤ 4 * A ^ 4 * X ^ 2 := by
  obtain ⟨f1, f2, w207706, w816711, w337210, w182488, w544219⟩ := w544193 A X hA1 hX
  have hK0 : 0 ≤ K := (abs_nonneg _).trans hx1
  have w671926 : 0 ≤ A := by linarith
  have w771466 : 1 ≤ A * w253539 := by
    have := mul_le_mul_of_nonneg_right hyA hy0.le
    rwa [inv_mul_cancel₀ hy0.ne'] at this
  have w966046 : 0 ≤ X := by linarith
  have w178556 : 0 ≤ A * X := mul_nonneg w671926 w966046
  have w454424 : 0 < w223984 := by linarith
  have w636052 : 0 < y2 := by linarith
  have w098243 : ∀ t M : ℝ, 0 ≤ t → t * w253539 ≤ M → t ≤ A * M := by
    intro t M ht h
    calc t = t * 1 := by ring
      _ ≤ t * (A * w253539) := mul_le_mul_of_nonneg_left w771466 ht
      _ = A * (t * w253539) := by ring
      _ ≤ A * M := mul_le_mul_of_nonneg_left h w671926
  have key := w081612 a b c d x1 w223984 w838305 y2 w795422 w588651
  rcases hc with hc0 | hc1
  ·
    subst hc0
    have w437290 : 0 < a * d := by linarith
    have w350689 : 1 ≤ |a| := by
      rcases ha with h | h
      · simp [h] at w437290
      · exact h
    have w110546 : 1 ≤ |d| := by
      rcases hd with h | h
      · simp [h] at w437290
      · exact h
    have w723733 : |a| * |d| ≤ X := by
      rw [← abs_mul, abs_of_pos w437290]; linarith
    have w913887 : |a| ≤ X :=
      (le_mul_of_one_le_right (abs_nonneg a) w110546).trans w723733
    have w311473 : |d| ≤ X :=
      (le_mul_of_one_le_left (abs_nonneg d) w350689).trans w723733
    have hb : b = w838305 * d - a * x1 := by linarith
    have w817308 : |b| ≤ 2 * A * X := by
      rw [hb]
      calc |w838305 * d - a * x1| ≤ |w838305 * d| + |a * x1| := abs_sub _ _
        _ = |w838305| * |d| + |a| * |x1| := by rw [abs_mul, abs_mul]
        _ ≤ A * X + X * A := by
            apply add_le_add
            · exact mul_le_mul (hx2.trans hKA) w311473 (abs_nonneg _) w671926
            · exact mul_le_mul w913887 (hx1.trans hKA) (abs_nonneg _) w966046
        _ = 2 * A * X := by ring
    have w148024 : |(0 : ℝ)| ≤ 4 * A ^ 4 * X ^ 2 := by
      rw [abs_zero]; linarith
    exact ⟨by linarith, by linarith, w148024, by linarith⟩
  ·
    have w009678 : 1 ≤ c ^ 2 := by
      have := one_le_pow₀ (n := 2) hc1
      rwa [sq_abs] at this
    have hcc : |c| ≤ c ^ 2 := by
      have : |c| * 1 ≤ |c| * |c| := mul_le_mul_of_nonneg_left hc1 (abs_nonneg c)
      rw [mul_one, abs_mul_abs_self] at this
      rwa [sq]
    generalize hp : c * x1 + d = p at w795422 w588651 key
    generalize w070265 : a * d - b * c = N at hN hNX key
    have hq : w223984 * (c ^ 2 * w223984 * y2) ≤ w223984 * N := by
      have : y2 * (c * w223984) ^ 2 ≤ y2 * (p ^ 2 + (c * w223984) ^ 2) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg p)) w636052.le
      calc w223984 * (c ^ 2 * w223984 * y2) = y2 * (c * w223984) ^ 2 := by ring
        _ ≤ y2 * (p ^ 2 + (c * w223984) ^ 2) := this
        _ = w223984 * N := by rw [key]; ring
    have w739035 : c ^ 2 * w223984 * y2 ≤ N := le_of_mul_le_mul_left hq w454424
    have w100856 : c ^ 2 * w223984 * y2 ≤ X := w739035.trans hNX
    have h1 : w223984 * w253539 ≤ X := by
      have : 1 * w223984 * w253539 ≤ c ^ 2 * w223984 * y2 :=
        mul_le_mul (mul_le_mul_of_nonneg_right w009678 w454424.le) hy2 hy0.le (by positivity)
      linarith
    have h2 : y2 * w253539 ≤ X := by
      have : 1 * w253539 * y2 ≤ c ^ 2 * w223984 * y2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul w009678 hy1 hy0.le (by positivity)) w636052.le
      linarith
    have w382475 : w223984 ≤ A * X := w098243 w223984 X w454424.le h1
    have w541813 : y2 ≤ A * X := w098243 y2 X w636052.le h2
    have w373653 : |c| * w223984 ≤ A * X := by
      apply w098243 _ _ (by positivity)
      have h5 : |c| * w223984 * w253539 ≤ c ^ 2 * w223984 * w253539 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcc w454424.le) hy0.le
      have w911673 : c ^ 2 * w223984 * w253539 ≤ c ^ 2 * w223984 * y2 :=
        mul_le_mul_of_nonneg_left hy2 (by positivity)
      linarith
    have w562137 : |c| ≤ A ^ 2 * X := by
      have w376869 : w253539 * w253539 ≤ w223984 * y2 := mul_le_mul hy1 hy2 hy0.le w454424.le
      have h7 : c ^ 2 * w253539 ≤ A * X := by
        apply w098243 _ _ (by positivity)
        have : c ^ 2 * (w253539 * w253539) ≤ c ^ 2 * (w223984 * y2) := mul_le_mul_of_nonneg_left w376869 (sq_nonneg c)
        calc c ^ 2 * w253539 * w253539 = c ^ 2 * (w253539 * w253539) := by ring
          _ ≤ c ^ 2 * (w223984 * y2) := this
          _ = c ^ 2 * w223984 * y2 := by ring
          _ ≤ X := w100856
      have w004267 : c ^ 2 ≤ A * (A * X) := w098243 _ _ (sq_nonneg c) h7
      calc |c| ≤ c ^ 2 := hcc
        _ ≤ A * (A * X) := w004267
        _ = A ^ 2 * X := by ring
    have hp2 : p ^ 2 * w253539 ≤ A * X * X := by
      have w754179 : y2 * p ^ 2 ≤ N * w223984 := by
        rw [← key]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) w636052.le
      have w206190 : N * w223984 ≤ X * (A * X) := mul_le_mul hNX w382475 w454424.le w966046
      have h12 : w253539 * p ^ 2 ≤ y2 * p ^ 2 := mul_le_mul_of_nonneg_right hy2 (sq_nonneg p)
      calc p ^ 2 * w253539 = w253539 * p ^ 2 := by ring
        _ ≤ X * (A * X) := by linarith
        _ = A * X * X := by ring
    have hpX : |p| ≤ A * X := by
      have h13 : p ^ 2 ≤ A * (A * X * X) := w098243 _ _ (sq_nonneg p) hp2
      have w428469 : p ^ 2 ≤ (A * X) ^ 2 := by
        calc p ^ 2 ≤ A * (A * X * X) := h13
          _ = (A * X) ^ 2 := by ring
      exact abs_le_of_sq_le_sq w428469 w178556
    have w311473 : |d| ≤ 2 * A ^ 3 * X ^ 2 := by
      have hd' : d = p - c * x1 := by rw [← hp]; ring
      rw [hd']
      calc |p - c * x1| ≤ |p| + |c * x1| := abs_sub _ _
        _ = |p| + |c| * |x1| := by rw [abs_mul]
        _ ≤ A * X + A ^ 2 * X * A := by
            apply add_le_add hpX
            exact mul_le_mul w562137 (hx1.trans hKA) (abs_nonneg _) (by positivity)
        _ ≤ 2 * A ^ 3 * X ^ 2 := f1
    have w913887 : |a| ≤ 2 * A ^ 3 * X ^ 2 := by
      have w147580 : |a| * w223984 ≤ 2 * A ^ 2 * X ^ 2 := by
        have : |a| * w223984 = |y2 * p + w838305 * (c * w223984)| := by
          rw [← w588651, abs_mul, abs_of_pos w454424]
        rw [this]
        calc |y2 * p + w838305 * (c * w223984)| ≤ |y2 * p| + |w838305 * (c * w223984)| := abs_add_le _ _
          _ = y2 * |p| + |w838305| * (|c| * w223984) := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos w636052, abs_of_pos w454424]
          _ ≤ A * X * (A * X) + A * (A * X) := by
              apply add_le_add
              · exact mul_le_mul w541813 hpX (abs_nonneg _) w178556
              · exact mul_le_mul (hx2.trans hKA) w373653 (by positivity) w671926
          _ ≤ 2 * A ^ 2 * X ^ 2 := f2
      have w306891 : |a| * w253539 ≤ 2 * A ^ 2 * X ^ 2 := by
        have := mul_le_mul_of_nonneg_left hy1 (abs_nonneg a)
        linarith
      have w299581 : |a| ≤ A * (2 * A ^ 2 * X ^ 2) := w098243 _ _ (abs_nonneg a) w306891
      calc |a| ≤ A * (2 * A ^ 2 * X ^ 2) := w299581
        _ = 2 * A ^ 3 * X ^ 2 := by ring
    have w817308 : |b| ≤ 4 * A ^ 4 * X ^ 2 := by
      have hb' : b = w838305 * p - y2 * (c * w223984) - a * x1 := by linarith
      have w643135 : y2 * (|c| * w223984) ≤ X := by
        have : y2 * (|c| * w223984) ≤ y2 * (c ^ 2 * w223984) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcc w454424.le) w636052.le
        calc y2 * (|c| * w223984) ≤ y2 * (c ^ 2 * w223984) := this
          _ = c ^ 2 * w223984 * y2 := by ring
          _ ≤ X := w100856
      rw [hb']
      calc |w838305 * p - y2 * (c * w223984) - a * x1| ≤ |w838305 * p - y2 * (c * w223984)| + |a * x1| := abs_sub _ _
        _ ≤ |w838305 * p| + |y2 * (c * w223984)| + |a * x1| := by
            have := abs_sub (w838305 * p) (y2 * (c * w223984)); linarith
        _ = |w838305| * |p| + y2 * (|c| * w223984) + |a| * |x1| := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos w636052, abs_of_pos w454424]
        _ ≤ A * (A * X) + X + 2 * A ^ 3 * X ^ 2 * A := by
            apply add_le_add (add_le_add ?_ w643135)
            · exact mul_le_mul w913887 (hx1.trans hKA) (abs_nonneg _) (by positivity)
            · exact mul_le_mul (hx2.trans hKA) hpX (abs_nonneg _) w671926
        _ ≤ 4 * A ^ 4 * X ^ 2 := w207706
    exact ⟨by linarith, w817308, by linarith, by linarith⟩

end w099071.H.w101039

namespace w099071.H

open w099071.H.w101039 in
theorem w617000 : w717186 := by
  intro n P
  refine ⟨4 * (1 + ((∑ j, (P.e j : ℝ)) + |P.B|) + P.w253539⁻¹) ^ 4, ?_⟩
  intro X u g i k hX hu hrel w557112
  have w521748 := w298000 P hu i
  have w051119 := w298000 P hu k
  have he0 : ∀ j, (0 : ℝ) ≤ (P.e j : ℝ) * u.im := fun j =>
    mul_nonneg (Nat.cast_nonneg _) (by linarith [hu.2.2])
  obtain ⟨w795422, w588651⟩ := w400307 hrel
  have hdet' : (g.det : ℝ) = (g 0 0 : ℝ) * g 1 1 - g 0 1 * g 1 0 := by
    rw [Matrix.det_fin_two]; push_cast; ring
  have hpos : (0 : ℝ) < g.det := by exact_mod_cast hrel.1
  have hK0 : (0 : ℝ) ≤ (∑ j, (P.e j : ℝ)) + |P.B| := (abs_nonneg _).trans w521748.1
  have hy : 0 < P.w253539 := P.w973946
  have hs := w091801 (g 0 0) (g 0 1) (g 1 0) (g 1 1) (P.β u i).re (P.β u i).im
    (P.β u k).re (P.β u k).im ((∑ j, (P.e j : ℝ)) + |P.B|) P.w253539 X
    (1 + ((∑ j, (P.e j : ℝ)) + |P.B|) + P.w253539⁻¹)
    (w526919 _) (w526919 _) (w526919 _) w521748.1 w051119.1 hy
    (by linarith [w521748.2, he0 i]) (by linarith [w051119.2, he0 k]) (by rw [← hdet']; exact hpos)
    (by rw [← hdet']; exact w557112) hX (by have := inv_pos.2 hy; linarith)
    (by have := inv_pos.2 hy; linarith) (by linarith) w795422 w588651
  intro a b
  fin_cases a <;> fin_cases b
  · exact hs.1
  · exact hs.2.1
  · exact hs.2.2.1
  · exact hs.2.2.2

end w099071.H
