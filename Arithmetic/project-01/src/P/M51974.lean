import Mathlib
import P.M84167
import P.M28201
import P.M26999

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.H.w101039

open Metric

noncomputable section

def w344779 {n : ℕ} (P : w099071.w558414 n) (i k : Fin n) (q : ℂ) : ℂ :=
  P.φ k q - (((P.e k : ℝ) / (P.e i : ℝ) : ℝ) : ℂ) * P.φ i q

def w563778 {n : ℕ} (P : w099071.w558414 n) (i k : Fin n) (C X : ℝ) : Set ℂ :=
  {u | u ∈ w099071.R ∧ C * X < u.im ∧ ∃ g : Matrix (Fin 2) (Fin 2) ℤ,
    w099071.w626052 g (P.β u i) (P.β u k) ∧ (g.det : ℝ) ≤ X ∧ (i = k → w358128 g)}

theorem w607780 (c x1 d w223984 y2 N : ℝ) (hy1 : 0 < w223984) (hy2 : 0 ≤ y2)
    (key : y2 * ((c * x1 + d) ^ 2 + (c * w223984) ^ 2) = N * w223984) : c ^ 2 * w223984 * y2 ≤ N := by
  have : y2 * (c * w223984) ^ 2 ≤ y2 * ((c * x1 + d) ^ 2 + (c * w223984) ^ 2) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hy2
  have h : w223984 * (c ^ 2 * w223984 * y2) ≤ w223984 * N := by
    calc w223984 * (c ^ 2 * w223984 * y2) = y2 * (c * w223984) ^ 2 := by ring
      _ ≤ y2 * ((c * x1 + d) ^ 2 + (c * w223984) ^ 2) := this
      _ = w223984 * N := by rw [key]; ring
  exact le_of_mul_le_mul_left h hy1

theorem w489509 {n : ℕ} (P : w099071.w558414 n) (i k : Fin n) (u : ℂ)
    (g : Matrix (Fin 2) (Fin 2) ℤ) (X C0 : ℝ) (w821773 : 1 ≤ P.w253539 * C0) (w221389 : 2 * |P.B| ≤ C0)
    (hX : 1 ≤ X) (hu : u ∈ w099071.R) (hIm : C0 * X < u.im)
    (hrel : w099071.w626052 g (P.β u i) (P.β u k)) (w557112 : (g.det : ℝ) ≤ X)
    (hpos : 0 < P.e i ∨ 0 < P.e k) (hns : i = k → w358128 g) :
    0 < P.e i ∧ 0 < P.e k ∧ i ≠ k ∧ g 1 1 ≠ 0 ∧ |(g 1 1 : ℝ)| ≤ X ∧
      w344779 P i k (w099071.w221971 u) = (((g 0 1 : ℝ) / (g 1 1 : ℝ) : ℝ) : ℂ) := by
  obtain ⟨w795422, w588651⟩ := w400307 hrel
  obtain ⟨hx1, hy1⟩ := w298000 P hu i
  obtain ⟨hx2, hy2⟩ := w298000 P hu k
  have hy0 := P.w973946
  have w468608 : 1 ≤ u.im := hu.2.2
  have w075072 : 0 < u.im := by linarith
  have w237572 : (0 : ℝ) ≤ (P.e i : ℝ) * u.im := mul_nonneg (Nat.cast_nonneg _) w075072.le
  have w532511 : (0 : ℝ) ≤ (P.e k : ℝ) * u.im := mul_nonneg (Nat.cast_nonneg _) w075072.le
  have w454424 : 0 < (P.β u i).im := by linarith
  have w636052 : 0 < (P.β u k).im := by linarith
  have hdet' : (g.det : ℝ) = (g 0 0 : ℝ) * g 1 1 - g 0 1 * g 1 0 := by
    rw [Matrix.det_fin_two]; push_cast; ring
  have hN : (0 : ℝ) < g.det := by exact_mod_cast hrel.1
  have key := w081612 _ _ _ _ _ _ _ _ w795422 w588651
  rw [← hdet'] at key
  have w966046 : 0 < X := by linarith
  have hCX : X ≤ P.w253539 * C0 * X := le_mul_of_one_le_left w966046.le w821773
  have hc : g 1 0 = 0 := by
    by_contra hc
    have hc1 : 1 ≤ |(g 1 0 : ℝ)| := (w526919 _).resolve_left (by exact_mod_cast hc)
    have w009678 : 1 ≤ (g 1 0 : ℝ) ^ 2 := by
      have := one_le_pow₀ (n := 2) hc1
      rwa [sq_abs] at this
    have w739035 := w607780 _ _ _ _ _ _ w454424 w636052.le key
    have h1 : (P.β u i).im * (P.β u k).im ≤ (g 1 0 : ℝ) ^ 2 * (P.β u i).im * (P.β u k).im := by
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) w009678
    have h3 : X < (P.β u i).im * (P.β u k).im := by
      rcases hpos with he | he
      · have he1 : (1 : ℝ) ≤ P.e i := by exact_mod_cast he
        have h4 : u.im ≤ (P.β u i).im := by nlinarith
        have h5 : (P.β u i).im * P.w253539 ≤ (P.β u i).im * (P.β u k).im :=
          mul_le_mul_of_nonneg_left (by linarith) w454424.le
        have w911673 : C0 * X * P.w253539 < (P.β u i).im * P.w253539 :=
          mul_lt_mul_of_pos_right (by linarith) hy0
        nlinarith
      · have he1 : (1 : ℝ) ≤ P.e k := by exact_mod_cast he
        have h4 : u.im ≤ (P.β u k).im := by nlinarith
        have h5 : P.w253539 * (P.β u k).im ≤ (P.β u i).im * (P.β u k).im :=
          mul_le_mul_of_nonneg_right (by linarith) w636052.le
        have w911673 : P.w253539 * (C0 * X) < P.w253539 * (P.β u k).im :=
          mul_lt_mul_of_pos_left (by linarith) hy0
        nlinarith
    linarith
  have hcR : (g 1 0 : ℝ) = 0 := by exact_mod_cast hc
  rw [hcR] at w795422 w588651 hdet'
  simp only [zero_mul, zero_add, mul_zero, sub_zero, add_zero] at w795422 w588651 hdet'
  have w437290 : (0 : ℝ) < (g 0 0 : ℝ) * g 1 1 := by rw [← hdet']; exact hN
  have ha0 : g 0 0 ≠ 0 := by
    intro h; rw [show (g 0 0 : ℝ) = 0 by exact_mod_cast h] at w437290; simp at w437290
  have w579870 : g 1 1 ≠ 0 := by
    intro h; rw [show (g 1 1 : ℝ) = 0 by exact_mod_cast h] at w437290; simp at w437290
  have w350689 : 1 ≤ |(g 0 0 : ℝ)| := (w526919 _).resolve_left (by exact_mod_cast ha0)
  have w110546 : 1 ≤ |(g 1 1 : ℝ)| := (w526919 _).resolve_left (by exact_mod_cast w579870)
  have w723733 : |(g 0 0 : ℝ)| * |(g 1 1 : ℝ)| ≤ X := by
    rw [← abs_mul, abs_of_pos w437290, ← hdet']; exact w557112
  have w913887 : |(g 0 0 : ℝ)| ≤ X :=
    (le_mul_of_one_le_right (abs_nonneg _) w110546).trans w723733
  have w311473 : |(g 1 1 : ℝ)| ≤ X :=
    (le_mul_of_one_le_left (abs_nonneg _) w350689).trans w723733
  have hm : g 0 0 * (P.e i : ℤ) = g 1 1 * (P.e k : ℤ) := by
    by_contra hm
    have hm0 : g 0 0 * (P.e i : ℤ) - g 1 1 * (P.e k : ℤ) ≠ 0 := sub_ne_zero.2 hm
    have hm1 := (w526919 (g 0 0 * (P.e i : ℤ) - g 1 1 * (P.e k : ℤ))).resolve_left
      (by exact_mod_cast hm0)
    push_cast at hm1
    rw [w511360, w511360] at w588651
    have hsi : |(P.φ i (w099071.w221971 u)).im| ≤ |P.B| :=
      (Complex.abs_im_le_norm _).trans (w232725 P w075072 i)
    have hsk : |(P.φ k (w099071.w221971 u)).im| ≤ |P.B| :=
      (Complex.abs_im_le_norm _).trans (w232725 P w075072 k)
    have w745081 : ((g 0 0 : ℝ) * P.e i - g 1 1 * P.e k) * u.im =
        (g 1 1 : ℝ) * (P.φ k (w099071.w221971 u)).im - g 0 0 * (P.φ i (w099071.w221971 u)).im := by
      linear_combination w588651
    have hB : |(g 1 1 : ℝ) * (P.φ k (w099071.w221971 u)).im - g 0 0 * (P.φ i (w099071.w221971 u)).im| ≤
        2 * |P.B| * X := by
      calc _ ≤ |(g 1 1 : ℝ) * (P.φ k (w099071.w221971 u)).im| + |(g 0 0 : ℝ) * (P.φ i (w099071.w221971 u)).im| :=
            abs_sub _ _
        _ = |(g 1 1 : ℝ)| * |(P.φ k (w099071.w221971 u)).im| + |(g 0 0 : ℝ)| * |(P.φ i (w099071.w221971 u)).im| := by
            rw [abs_mul, abs_mul]
        _ ≤ X * |P.B| + X * |P.B| := by
            apply add_le_add
            · exact mul_le_mul w311473 hsk (abs_nonneg _) w966046.le
            · exact mul_le_mul w913887 hsi (abs_nonneg _) w966046.le
        _ = 2 * |P.B| * X := by ring
    have h7 : u.im ≤ |((g 0 0 : ℝ) * P.e i - g 1 1 * P.e k) * u.im| := by
      rw [abs_mul, abs_of_pos w075072]
      exact le_mul_of_one_le_left w075072.le hm1
    rw [w745081] at h7
    have w376869 : 2 * |P.B| * X ≤ C0 * X := mul_le_mul_of_nonneg_right w221389 w966046.le
    linarith
  have w789554 : 0 < P.e k := by
    by_contra h
    have h0 : P.e k = 0 := by omega
    rw [h0] at hm
    simp only [Nat.cast_zero, mul_zero, mul_eq_zero, Nat.cast_eq_zero] at hm
    rcases hm with h1 | h1
    · exact ha0 h1
    · rcases hpos with h2 | h2 <;> omega
  have w429416 : 0 < P.e i := by
    by_contra h
    have h0 : P.e i = 0 := by omega
    rw [h0] at hm
    simp only [Nat.cast_zero, mul_zero, zero_eq_mul, Nat.cast_eq_zero] at hm
    rcases hm with h1 | h1
    · exact w579870 h1
    · omega
  have hik : i ≠ k := by
    intro hik
    subst hik
    have w397599 : g 0 0 = g 1 1 := by
      have hpe : (P.e i : ℤ) ≠ 0 := by exact_mod_cast w429416.ne'
      exact mul_right_cancel₀ hpe hm
    have w682938 : (g 0 0 : ℝ) = g 1 1 := by exact_mod_cast w397599
    have hb : (g 0 1 : ℝ) = 0 := by rw [w682938] at w795422; linarith
    have hb' : g 0 1 = 0 := by exact_mod_cast hb
    apply hns rfl
    refine ⟨g 0 0, ?_⟩
    ext x y
    fin_cases x <;> fin_cases y <;>
      simp only [Matrix.scalar_apply, Matrix.diagonal_apply] <;> simp [hc, hb', w397599]
  refine ⟨w429416, w789554, hik, w579870, w311473, ?_⟩
  have h2 := hrel.2
  have w772902 : (g 1 0 : ℂ) = 0 := by exact_mod_cast hc
  rw [w772902, zero_mul, zero_add] at h2
  simp only [w099071.w558414.β] at h2
  have w618577 : (g 0 0 : ℂ) * (P.e i : ℂ) = (g 1 1 : ℂ) * (P.e k : ℂ) := by exact_mod_cast hm
  have w575619 : (P.e i : ℂ) ≠ 0 := by exact_mod_cast w429416.ne'
  have w385885 : (g 1 1 : ℂ) ≠ 0 := by exact_mod_cast w579870
  have hr : (P.e k : ℂ) / (P.e i : ℂ) * (g 1 1 : ℂ) = (g 0 0 : ℂ) := by
    rw [div_mul_eq_mul_div, div_eq_iff w575619]
    linear_combination (-1 : ℂ) * w618577
  unfold w344779
  push_cast
  rw [eq_div_iff w385885]
  linear_combination (-1 : ℂ) * h2 + u * w618577 - P.φ i (w099071.w221971 u) * hr


theorem w781971 {u u' : ℂ} (hu : u ∈ w099071.R) (hu' : u' ∈ w099071.R) (h : w099071.w221971 u = w099071.w221971 u')
    (w795422 : (u.re = 1 ∧ u'.re = 1) ∨ (u.re ≠ 1 ∧ u'.re ≠ 1)) : u = u' := by
  unfold w099071.w221971 at h
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have w409795 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hm' : u = u' + m := by
    apply mul_left_cancel₀ w409795
    rw [hm]; ring
  have w048289 : u.re = u'.re + m := by rw [hm']; simp
  obtain ⟨a0, a1, _⟩ := hu
  obtain ⟨w277002, w747348, _⟩ := hu'
  have hm0 : m = 0 := by
    rcases w795422 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : (m : ℝ) = 0 := by linarith
      exact_mod_cast this
    · have w860464 : u.re < 1 := lt_of_le_of_ne a1 h1
      have h2' : u'.re < 1 := lt_of_le_of_ne w747348 h2
      have hlt : (m : ℝ) < 1 := by linarith
      have hgt : (-1 : ℝ) < m := by linarith
      have hlt' : m < 1 := by exact_mod_cast hlt
      have w602823 : -1 < m := by exact_mod_cast hgt
      omega
  rw [hm', hm0]; simp

theorem w721972 (Z : Set ℂ) : (w099071.R ∩ w099071.w221971 ⁻¹' Z).encard ≤ 2 * Z.encard := by
  set T := w099071.R ∩ w099071.w221971 ⁻¹' Z
  have hsplit : T = (T ∩ {u | u.re = 1}) ∪ (T ∩ {u | u.re ≠ 1}) := by
    ext u; by_cases h : u.re = 1 <;> simp [h]
  have h1 : (T ∩ {u | u.re = 1}).encard ≤ Z.encard := by
    have hinj : Set.InjOn w099071.w221971 (T ∩ {u | u.re = 1}) := by
      intro u hu u' hu' h
      exact w781971 hu.1.1 hu'.1.1 h (Or.inl ⟨hu.2, hu'.2⟩)
    rw [← hinj.encard_image]
    apply Set.encard_le_encard
    rintro _ ⟨u, hu, rfl⟩
    exact hu.1.2
  have h2 : (T ∩ {u | u.re ≠ 1}).encard ≤ Z.encard := by
    have hinj : Set.InjOn w099071.w221971 (T ∩ {u | u.re ≠ 1}) := by
      intro u hu u' hu' h
      exact w781971 hu.1.1 hu'.1.1 h (Or.inr ⟨hu.2, hu'.2⟩)
    rw [← hinj.encard_image]
    apply Set.encard_le_encard
    rintro _ ⟨u, hu, rfl⟩
    exact hu.1.2
  rw [hsplit, two_mul]
  exact (Set.encard_union_le _ _).trans (add_le_add h1 h2)

theorem w489201 (b d w277002 d0 : ℤ) (hd : d ≠ 0) (w579870 : d0 ≠ 0) (X : ℝ) (w311473 : |(d : ℝ)| ≤ X)
    (w180764 : |(d0 : ℝ)| ≤ X) (h : |(b : ℝ) / d - w277002 / d0| < 1 / X ^ 2) :
    (b : ℝ) / d = w277002 / d0 := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have w679319 : (d0 : ℝ) ≠ 0 := by exact_mod_cast w579870
  by_contra w713276
  have heq : (b : ℝ) / d - w277002 / d0 = ((b * d0 - w277002 * d : ℤ) : ℝ) / ((d : ℝ) * d0) := by
    push_cast; field_simp
  have hm : b * d0 - w277002 * d ≠ 0 := by
    intro hm
    apply w713276
    rw [div_eq_div_iff hdR w679319]
    have : ((b * d0 - w277002 * d : ℤ) : ℝ) = 0 := by exact_mod_cast hm
    push_cast at this
    linarith
  have hm1 := (w526919 (b * d0 - w277002 * d)).resolve_left (by exact_mod_cast hm)
  rw [heq, abs_div, abs_mul] at h
  have hpos : 0 < |(d : ℝ)| * |(d0 : ℝ)| := mul_pos (abs_pos.2 hdR) (abs_pos.2 w679319)
  have w966046 : 0 ≤ X := (abs_nonneg _).trans w311473
  have hle : |(d : ℝ)| * |(d0 : ℝ)| ≤ X ^ 2 := by
    rw [sq]; exact mul_le_mul w311473 w180764 (abs_nonneg _) w966046
  have h3 : 1 / X ^ 2 ≤ 1 / (|(d : ℝ)| * |(d0 : ℝ)|) := one_div_le_one_div_of_le hpos hle
  have h4 : 1 / (|(d : ℝ)| * |(d0 : ℝ)|) ≤ |((b * d0 - w277002 * d : ℤ) : ℝ)| / (|(d : ℝ)| * |(d0 : ℝ)|) :=
    div_le_div_of_nonneg_right hm1 hpos.le
  linarith

theorem w523493 (C X t : ℝ) (hC : 1 ≤ C) (hX : 1 ≤ X) (ht : C * X < t) :
    Real.exp (-2 * Real.pi * t) < 1 / C ∧ 2 * C * X ^ 2 * Real.exp (-2 * Real.pi * t) < 1 := by
  have hE : Real.exp (2 * Real.pi * t) * Real.exp (-2 * Real.pi * t) = 1 := by
    rw [← Real.exp_add, show 2 * Real.pi * t + -2 * Real.pi * t = 0 by ring, Real.exp_zero]
  have hpi := Real.pi_gt_three
  have hCX : C ≤ C * X := le_mul_of_one_le_right (by linarith) hX
  have w846707 : 0 < t := by linarith
  have hep := Real.exp_pos (-2 * Real.pi * t)
  have hq := Real.quadratic_le_exp_of_nonneg (x := 2 * Real.pi * t) (by positivity)
  constructor
  · have h1 : C < Real.exp (2 * Real.pi * t) := by nlinarith
    rw [lt_div_iff₀ (by linarith)]
    calc Real.exp (-2 * Real.pi * t) * C < Real.exp (-2 * Real.pi * t) * Real.exp (2 * Real.pi * t) :=
          mul_lt_mul_of_pos_left h1 hep
      _ = 1 := by rw [mul_comm, hE]
  · have h2 : (C * X) ^ 2 < t ^ 2 := by
      have : 0 ≤ C * X := by positivity
      nlinarith
    have h3 : C * X ^ 2 ≤ (C * X) ^ 2 := by
      have : C * X ^ 2 ≤ C * (C * X ^ 2) := le_mul_of_one_le_left (by positivity) hC
      nlinarith
    have w914291 : 1 ≤ Real.pi ^ 2 := by nlinarith
    have h4 : 2 * t ^ 2 ≤ (2 * Real.pi * t) ^ 2 / 2 := by
      have : t ^ 2 ≤ Real.pi ^ 2 * t ^ 2 := le_mul_of_one_le_left (sq_nonneg t) w914291
      calc 2 * t ^ 2 ≤ 2 * (Real.pi ^ 2 * t ^ 2) := by linarith
        _ = (2 * Real.pi * t) ^ 2 / 2 := by ring
    have h1 : 2 * C * X ^ 2 < Real.exp (2 * Real.pi * t) := by nlinarith
    calc 2 * C * X ^ 2 * Real.exp (-2 * Real.pi * t)
        < Real.exp (2 * Real.pi * t) * Real.exp (-2 * Real.pi * t) := mul_lt_mul_of_pos_right h1 hep
      _ = 1 := hE

theorem w052847 {n : ℕ} (P : w099071.w558414 n) (i k : Fin n) :
    DifferentiableOn ℂ (w344779 P i k) (ball 0 1) :=
  (P.diff k).sub ((differentiableOn_const _).mul (P.diff i))

theorem w777737 {n : ℕ} (P : w099071.w558414 n) (i k : Fin n) (q : ℂ) (hq : q ∈ ball (0 : ℂ) 1) :
    ‖w344779 P i k q‖ ≤ |P.B| * (1 + (P.e k : ℝ) / (P.e i : ℝ)) := by
  have hr0 : (0 : ℝ) ≤ (P.e k : ℝ) / (P.e i : ℝ) := by positivity
  have h1 := (P.bound k q hq).trans (le_abs_self P.B)
  have h2 := (P.bound i q hq).trans (le_abs_self P.B)
  unfold w344779
  calc ‖P.φ k q - (((P.e k : ℝ) / (P.e i : ℝ) : ℝ) : ℂ) * P.φ i q‖
      ≤ ‖P.φ k q‖ + ‖(((P.e k : ℝ) / (P.e i : ℝ) : ℝ) : ℂ) * P.φ i q‖ := norm_sub_le _ _
    _ = ‖P.φ k q‖ + (P.e k : ℝ) / (P.e i : ℝ) * ‖P.φ i q‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
    _ ≤ |P.B| + (P.e k : ℝ) / (P.e i : ℝ) * |P.B| := by
        apply add_le_add h1
        exact mul_le_mul_of_nonneg_left h2 hr0
    _ = |P.B| * (1 + (P.e k : ℝ) / (P.e i : ℝ)) := by ring

theorem w302308 {n : ℕ} (P : w099071.w558414 n) (i k : Fin n) (q : ℂ) (hq : q ∈ ball (0 : ℂ) 1) :
    ‖w344779 P i k q - w344779 P i k 0‖ ≤ 2 * (|P.B| * (1 + (P.e k : ℝ) / (P.e i : ℝ))) * ‖q‖ := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hmaps : Set.MapsTo (w344779 P i k) (ball 0 1)
      (closedBall (w344779 P i k 0) (2 * (|P.B| * (1 + (P.e k : ℝ) / (P.e i : ℝ))))) := by
    intro z hz
    rw [mem_closedBall]
    calc dist (w344779 P i k z) (w344779 P i k 0) ≤ ‖w344779 P i k z‖ + ‖w344779 P i k 0‖ := dist_le_norm_add_norm _ _
      _ ≤ _ := by linarith [w777737 P i k z hz, w777737 P i k 0 h0]
  have := Complex.dist_le_div_mul_dist_of_mapsTo_ball (w052847 P i k) hmaps hq
  rw [dist_eq_norm, dist_zero_right, div_one] at this
  exact this

theorem w397660 {n : ℕ} (P : w099071.w558414 n) (S₀ : Finset (Fin n)) (i k : Fin n)
    (hind : w099071.Indep P S₀) (hi : i ∈ S₀) (hk : k ∈ S₀) (hik : i ≠ k) (w429416 : 0 < P.e i)
    (v0 : ℂ) : ∃ q ∈ ball (0 : ℂ) 1, w344779 P i k q ≠ v0 := by
  by_contra hcon
  simp only [not_exists, not_and, ne_eq, not_not] at hcon
  let r : ℂ := (((P.e k : ℝ) / (P.e i : ℝ) : ℝ) : ℂ)
  let Q : MvPolynomial S₀ ℂ := MvPolynomial.X ⟨k, hk⟩ - MvPolynomial.C r * MvPolynomial.X ⟨i, hi⟩ -
    MvPolynomial.C v0
  have w575619 : (P.e i : ℂ) ≠ 0 := by exact_mod_cast w429416.ne'
  have hr : r * (P.e i : ℂ) = (P.e k : ℂ) := by
    simp only [r]; push_cast; field_simp
  have hQ : Q = 0 := by
    apply hind
    intro u hu
    have hq := hcon (w099071.w221971 u) (w657218 hu)
    simp only [Q, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, w099071.w558414.β]
    unfold w344779 at hq
    linear_combination hq - u * hr
  have w000881 := congrArg (MvPolynomial.eval (fun s : S₀ => if (s : Fin n) = k then v0 + 1 else 0)) hQ
  simp [Q, hik] at w000881

end


open w099071.A in
theorem w145085 {n : ℕ} (P : w099071.w558414 n) (S₀ : Finset (Fin n)) (i k : Fin n)
    (hind : w099071.Indep P S₀) (hi : i ∈ S₀ ∨ P.e i = 0) (hk : k ∈ S₀ ∨ P.e k = 0)
    (hpos : 0 < P.e i ∨ 0 < P.e k) :
    ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X → (w563778 P i k C X).Finite ∧ ((w563778 P i k C X).ncard : ℝ) ≤ C := by
  have hy0 := P.w973946
  have hB0 := abs_nonneg P.B
  have w265220 : 0 < 1 / P.w253539 := one_div_pos.2 hy0
  by_cases w137697 : 0 < P.e i ∧ 0 < P.e k ∧ i ≠ k
  swap
  · refine ⟨1 / P.w253539 + 2 * |P.B|, fun X hX => ?_⟩
    have w821773 : 1 ≤ P.w253539 * (1 / P.w253539 + 2 * |P.B|) := by
      rw [mul_add, mul_one_div_cancel hy0.ne']
      have := mul_nonneg hy0.le (by positivity : (0 : ℝ) ≤ 2 * |P.B|)
      linarith
    have hempty : w563778 P i k (1 / P.w253539 + 2 * |P.B|) X = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      rintro u ⟨hu, hIm, g, hrel, w557112, hns⟩
      obtain ⟨h1, h2, h3, -⟩ :=
        w489509 P i k u g X _ w821773 (by linarith) hX hu hIm hrel w557112 hpos hns
      exact w137697 ⟨h1, h2, h3⟩
    rw [hempty, Set.ncard_empty]
    refine ⟨Set.finite_empty, ?_⟩
    push_cast
    positivity
  obtain ⟨w429416, w789554, hik⟩ := w137697
  have hiS : i ∈ S₀ := hi.resolve_right w429416.ne'
  have w302204 : k ∈ S₀ := hk.resolve_right w789554.ne'
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = |P.B| * (1 + (P.e k : ℝ) / (P.e i : ℝ)) := ⟨_, rfl⟩
  have w646646 : 0 ≤ M := by rw [hM]; positivity
  obtain ⟨μ, κ, hA⟩ := w663006 2 ![fun _ => (1 : ℂ), w344779 P i k] (ball 0 1) {0} (1 / 4)
    isOpen_ball ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩)
    (by
      intro j
      fin_cases j
      · exact differentiableOn_const _
      · exact w052847 P i k)
    isCompact_singleton (by norm_num) (by norm_num)
    (by
      intro ζ hζ
      rw [Set.mem_singleton_iff.1 hζ]
      exact ball_subset_ball (by norm_num))
  have hsum : ∀ v0 q : ℂ,
      ∑ j, (![-v0, 1] : Fin 2 → ℂ) j * (![fun _ => (1 : ℂ), w344779 P i k] : Fin 2 → ℂ → ℂ) j q =
        w344779 P i k q - v0 := by
    intro v0 q
    simp [Fin.sum_univ_two]
    ring
  have w039027 : ∀ v0 : ℂ, w214664 μ κ (1 / 4)
      (fun q => ∑ j, (![-v0, 1] : Fin 2 → ℂ) j *
        (![fun _ => (1 : ℂ), w344779 P i k] : Fin 2 → ℂ → ℂ) j q) 0 := by
    intro v0
    obtain ⟨q, hq, w713276⟩ := w397660 P S₀ i k hind hiS w302204 hik w429416 v0
    exact hA _ ⟨q, hq, by rw [hsum]; exact sub_ne_zero.2 w713276⟩ 0 (Set.mem_singleton 0)
  have hκ : 1 ≤ κ := (w039027 0).1
  have hθ : 0 < v384309 μ κ := by
    unfold v384309
    have : 0 < κ := by linarith
    positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ,
      C = 1 / P.w253539 + 2 * |P.B| + (2 * M + 1) + 4 / v384309 μ κ + 2 * (μ : ℝ) := ⟨_, rfl⟩
  have w476589 : 0 < 4 / v384309 μ κ := by positivity
  have hμ0 : (0 : ℝ) ≤ 2 * (μ : ℝ) := by positivity
  have w297711 : 1 ≤ C := by rw [hC]; linarith
  have w821773 : 1 ≤ P.w253539 * C := by
    have : P.w253539 * C = 1 + P.w253539 * (2 * |P.B| + (2 * M + 1) + 4 / v384309 μ κ + 2 * (μ : ℝ)) := by
      rw [hC]; field_simp; ring
    rw [this]
    have := mul_nonneg hy0.le (by positivity : (0 : ℝ) ≤ 2 * |P.B| + (2 * M + 1) +
      4 / v384309 μ κ + 2 * (μ : ℝ))
    linarith
  have w221389 : 2 * |P.B| ≤ C := by rw [hC]; linarith
  have w234689 : 2 * M ≤ C := by rw [hC]; linarith
  have w726338 : 4 / v384309 μ κ ≤ C := by rw [hC]; linarith
  have w522864 : 2 * (μ : ℝ) ≤ C := by rw [hC]; linarith
  refine ⟨C, fun X hX => ?_⟩
  have w966046 : 0 < X := by linarith
  have w167635 : ∀ u ∈ w563778 P i k C X, ∃ b d : ℤ, d ≠ 0 ∧ |(d : ℝ)| ≤ X ∧
      w344779 P i k (w099071.w221971 u) = (((b : ℝ) / (d : ℝ) : ℝ) : ℂ) ∧
        ‖w099071.w221971 u‖ < v384309 μ κ * (1 / 4) ∧
          ‖w344779 P i k (w099071.w221971 u) - w344779 P i k 0‖ < 1 / (2 * X ^ 2) := by
    rintro u ⟨hu, hIm, g, hrel, w557112, hns⟩
    obtain ⟨-, -, -, w579870, w311473, hχ⟩ := w489509 P i k u g X C w821773 w221389 hX hu hIm hrel w557112 hpos hns
    obtain ⟨he1, w441559⟩ := w523493 C X u.im w297711 hX hIm
    have hnorm : ‖w099071.w221971 u‖ = Real.exp (-2 * Real.pi * u.im) := w099071.w682405 u
    refine ⟨g 0 1, g 1 1, w579870, w311473, hχ, ?_, ?_⟩
    · rw [hnorm]
      have h5 : 1 / C ≤ v384309 μ κ * (1 / 4) := by
        rw [one_div_le (by linarith) (by positivity)]
        calc 1 / (v384309 μ κ * (1 / 4)) = 4 / v384309 μ κ := by field_simp
          _ ≤ C := w726338
      linarith
    · have w005232 := w302308 P i k (w099071.w221971 u) (w657218 (by linarith [hu.2.2]))
      rw [← hM, hnorm] at w005232
      have hep := Real.exp_pos (-2 * Real.pi * u.im)
      have w911673 : 2 * M * Real.exp (-2 * Real.pi * u.im) * (2 * X ^ 2) < 1 := by
        have : 2 * M * Real.exp (-2 * Real.pi * u.im) * (2 * X ^ 2) ≤
            2 * C * X ^ 2 * Real.exp (-2 * Real.pi * u.im) := by
          have h7 : 0 ≤ Real.exp (-2 * Real.pi * u.im) * (X ^ 2) := by positivity
          nlinarith
        linarith
      have w376869 : 2 * M * Real.exp (-2 * Real.pi * u.im) < 1 / (2 * X ^ 2) := by
        rw [lt_div_iff₀ (by positivity)]; exact w911673
      linarith
  by_cases w713276 : (w563778 P i k C X).Nonempty
  · obtain ⟨u0, hu0⟩ := w713276
    obtain ⟨w277002, d0, w087915, w180764, w549795, -, w375447⟩ := w167635 u0 hu0
    have w512847 := w079355 μ κ (1 / 4) _ 0 (by norm_num) (w039027 (w344779 P i k (w099071.w221971 u0)))
    have hsub : w563778 P i k C X ⊆ w099071.R ∩ w099071.w221971 ⁻¹'
        {z | z ∈ ball (0 : ℂ) (v384309 μ κ * (1 / 4)) ∧
          (fun q => ∑ j, (![-(w344779 P i k (w099071.w221971 u0)), 1] : Fin 2 → ℂ) j *
            (![fun _ => (1 : ℂ), w344779 P i k] : Fin 2 → ℂ → ℂ) j q) z = 0} := by
      intro u hu
      obtain ⟨b, d, w579870, w311473, hχ, w740289, w005232⟩ := w167635 u hu
      refine ⟨hu.1, mem_ball_zero_iff.2 w740289, ?_⟩
      show ∑ j, _ = 0
      rw [hsum, sub_eq_zero]
      have w337904 : |(b : ℝ) / d - w277002 / d0| < 1 / X ^ 2 := by
        have w004267 : ((((b : ℝ) / d - w277002 / d0 : ℝ)) : ℂ) =
            w344779 P i k (w099071.w221971 u) - w344779 P i k (w099071.w221971 u0) := by
          rw [hχ, w549795]; push_cast; ring
        have w754179 : ‖w344779 P i k (w099071.w221971 u) - w344779 P i k (w099071.w221971 u0)‖ ≤
            ‖w344779 P i k (w099071.w221971 u) - w344779 P i k 0‖ + ‖w344779 P i k (w099071.w221971 u0) - w344779 P i k 0‖ := by
          have := norm_sub_le (w344779 P i k (w099071.w221971 u) - w344779 P i k 0)
            (w344779 P i k (w099071.w221971 u0) - w344779 P i k 0)
          rwa [sub_sub_sub_cancel_right] at this
        have w206190 : 1 / (2 * X ^ 2) + 1 / (2 * X ^ 2) = 1 / X ^ 2 := by
          field_simp; ring
        rw [← Real.norm_eq_abs, ← Complex.norm_real, w004267]
        linarith
      have w688553 := w489201 b d w277002 d0 w579870 w087915 X w311473 w180764 w337904
      rw [hχ, w549795, w688553]
    have w262127 : (w563778 P i k C X).encard ≤ ((2 * μ : ℕ) : ℕ∞) := by
      refine (Set.encard_le_encard hsub).trans ((w721972 _).trans ?_)
      push_cast
      gcongr
    refine ⟨Set.finite_of_encard_le_coe w262127, ?_⟩
    have hnc : (w563778 P i k C X).ncard ≤ 2 * μ := by
      rw [Set.ncard_def]
      exact ENat.toNat_le_of_le_natCast w262127
    have : ((w563778 P i k C X).ncard : ℝ) ≤ 2 * (μ : ℝ) := by exact_mod_cast hnc
    linarith
  · rw [Set.not_nonempty_iff_eq_empty.1 w713276, Set.ncard_empty]
    refine ⟨Set.finite_empty, ?_⟩
    push_cast
    linarith

end w099071.H.w101039

namespace w099071.H

theorem w466789 : w862569 := by
  intro n P S₀ i k hind hi hk hpos
  exact w099071.H.w101039.w145085 P S₀ i k hind hi hk hpos

end w099071.H
