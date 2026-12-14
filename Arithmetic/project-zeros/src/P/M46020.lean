module
public import P.M06661
public import P.M48366
public import P.M23067

@[expose] public section

noncomputable section

namespace w920300.Base.w013444

open w883580 w920300

def w986759 (C₀ : ℝ) : ℕ := 4 * ⌈C₀⌉₊ + 20

def w225737 (C₀ w915899 : ℝ) : ℝ := |w915899| + 4 * C₀ + 19

def w096699 (C₀ C : ℝ) : ℝ := Real.sqrt (2 * C₀ + 10) + 2 * C

def w913781 (C₀ C ϑ B : ℝ) : ℝ := 10 * (w096699 C₀ C + C + 1) * (|B| / ϑ + 1)

def w909082 (C₀ C w915899 : ℝ) : ℝ := C * w225737 C₀ w915899 + 1 + w096699 C₀ C ^ 2

def w849719 (C₀ : ℝ) (K : ℕ) : ℕ := 100 * (2 * K + w986759 C₀ + 5)

def w191290 (C₀ C ϑ B : ℝ) : ℝ := max 3 (max (2 * C) (4 * w913781 C₀ C ϑ B ^ 2))

def w411516 (C₀ C w915899 ϑ B : ℝ) : ℝ :=
  max (10 ^ 9) (max ((C + 1) ^ (40 / 7 : ℝ)) (max (w191290 C₀ C ϑ B ^ (1 / ϑ)) (4 * C * w225737 C₀ w915899 * 10 ^ 9)))

theorem w124261 (C₀ : ℝ) (K : ℕ) : 2500 ≤ w849719 C₀ K ∧ 2 * K + 2 + w986759 C₀ ≤ w849719 C₀ K := by
  unfold w849719 w986759; constructor <;> omega

theorem w640996 {C₀ C w915899 : ℝ} (hC₀ : 0 < C₀) (hC : 0 < C) : 0 < w909082 C₀ C w915899 := by
  have h3 : 0 < w225737 C₀ w915899 := by unfold w225737; have := abs_nonneg w915899; linarith
  have := mul_pos hC h3
  unfold w909082; nlinarith [sq_nonneg (w096699 C₀ C)]

structure w306008 (C₀ C w915899 ϑ B : ℝ) (K ce : ℕ) (x : ℝ) (sc : w816080) (h ε Θ : ℝ) (n κ w625294 N : ℕ) : Prop where
  hC₀ : 0 < C₀
  hC : 0 < C
  w370961 : 0 < ϑ
  w251914 : 10 ^ 9 ≤ x
  hxC : C + 1 ≤ x ^ (7 / 40 : ℝ)
  hxK : 4 * C * w225737 C₀ w915899 * 10 ^ 9 ≤ x
  hn3 : 3 ≤ (n : ℝ)
  w929843 : 2 * C ≤ n
  w607361 : 4 * w913781 C₀ C ϑ B ^ 2 ≤ n
  hS : w665743.w864537 ce (w849719 C₀ K) B x sc h
  hε : ε = (n : ℝ) ^ (-(2 * C₀ + 8))
  hκ : κ = ⌈ε⁻¹ ^ 2⌉₊
  hxn : x ^ ϑ ≤ n
  hnx : (n : ℝ) ≤ x ^ (0.95 : ℝ)
  w719298 : x ≤ Θ
  w671688 : Θ ^ w849719 C₀ K ≤ sc.T
  w271105 : Real.log w625294 ≤ w915899 * n * Real.log n
  hN1 : 1 ≤ N
  hN2 : Θ ^ (2 * K) ≤ N
  w360284 : (N : ℝ) ≤ Θ ^ (2 * K + 1)

theorem w620569 {C₀ C w915899 ϑ B : ℝ} {K ce : ℕ} {x : ℝ} {sc : w816080} {h ε Θ : ℝ} {n κ w625294 N : ℕ}
    (hC₀ : 0 < C₀) (hC : 0 < C) (w370961 : 0 < ϑ) (hx : w411516 C₀ C w915899 ϑ B ≤ x)
    (hS : w665743.w864537 ce (w849719 C₀ K) B x sc h) (hε : ε = (n : ℝ) ^ (-(2 * C₀ + 8)))
    (hκ : κ = ⌈ε⁻¹ ^ 2⌉₊) (hxn : x ^ ϑ ≤ n) (hnx : (n : ℝ) ≤ x ^ (0.95 : ℝ)) (w719298 : x ≤ Θ)
    (w671688 : Θ ^ w849719 C₀ K ≤ sc.T) (w271105 : Real.log w625294 ≤ w915899 * n * Real.log n) (hN1 : 1 ≤ N)
    (hN2 : Θ ^ (2 * K) ≤ N) (w360284 : (N : ℝ) ≤ Θ ^ (2 * K + 1)) :
    w306008 C₀ C w915899 ϑ B K ce x sc h ε Θ n κ w625294 N := by
  have w004267 : (10 : ℝ) ^ 9 ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : (C + 1) ^ (40 / 7 : ℝ) ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx3 : w191290 C₀ C ϑ B ^ (1 / ϑ) ≤ x :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hx
  have w501123 : 4 * C * w225737 C₀ w915899 * 10 ^ 9 ≤ x :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hx
  have w970169 : 0 ≤ w191290 C₀ C ϑ B := le_trans (by norm_num) (le_max_left _ _)
  have w453417 : w191290 C₀ C ϑ B ≤ n := by
    have h1 : (w191290 C₀ C ϑ B ^ (1 / ϑ)) ^ ϑ ≤ x ^ ϑ :=
      Real.rpow_le_rpow (Real.rpow_nonneg w970169 _) hx3 w370961.le
    rw [← Real.rpow_mul w970169, one_div, inv_mul_cancel₀ w370961.ne', Real.rpow_one] at h1
    exact h1.trans hxn
  have w821773 : 0 ≤ C + 1 := by linarith
  have hxC : C + 1 ≤ x ^ (7 / 40 : ℝ) := by
    have h1 : ((C + 1) ^ (40 / 7 : ℝ)) ^ (7 / 40 : ℝ) ≤ x ^ (7 / 40 : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg w821773 _) hx2 (by norm_num)
    rwa [← Real.rpow_mul w821773, show (40 / 7 : ℝ) * (7 / 40) = 1 by norm_num, Real.rpow_one] at h1
  exact ⟨hC₀, hC, w370961, w004267, hxC, w501123, le_trans (le_max_left _ _) w453417,
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) w453417,
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) w453417, hS, hε, hκ, hxn, hnx, w719298, w671688,
    w271105, hN1, hN2, w360284⟩

namespace w306008

variable {C₀ C w915899 ϑ B : ℝ} {K ce : ℕ} {x : ℝ} {sc : w816080} {h ε Θ : ℝ} {n κ w625294 N : ℕ}
  (H : w306008 C₀ C w915899 ϑ B K ce x sc h ε Θ n κ w625294 N)
include H

theorem w740938 : 1 ≤ x := le_trans (by norm_num) H.w251914

theorem w351706 : x ≤ sc.T :=
  (le_self_pow₀ H.w740938 (by have := (w124261 C₀ K).1; omega)).trans H.hS.w487912

theorem w729447 : 10 ^ 9 ≤ sc.T := H.w251914.trans H.w351706

theorem w501820 : 1 ≤ sc.T := le_trans (by norm_num) H.w729447

theorem w304993 : 1 ≤ Θ := H.w740938.trans H.w719298

theorem w398418 : 1 ≤ h := (one_le_pow₀ H.w501820).trans H.hS.w712866

theorem w054410 : (0 : ℝ) < n := by linarith [H.hn3]

theorem w098468 : (1 : ℝ) ≤ n := by linarith [H.hn3]

theorem w660491 : (n : ℝ) ≤ x := by
  have := Real.rpow_le_rpow_of_exponent_le H.w740938 (show (0.95 : ℝ) ≤ 1 by norm_num)
  rw [Real.rpow_one] at this
  exact H.hnx.trans this

theorem w779671 : 1 ≤ Real.log n := by
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9, H.hn3])

theorem w578708 : Real.log n ≤ n := by linarith [Real.log_le_sub_one_of_pos H.w054410]

theorem w732675 : (1 : ℝ) ≤ N := by exact_mod_cast H.hN1

theorem w354834 : 0 ≤ w648824.v670591 sc 9 := Real.rpow_nonneg (by linarith [H.w501820]) _

theorem w909758 : w648824.v670591 sc 9 ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos H.w501820 (by norm_num)

theorem w394508 : Real.log sc.T ≤ |B| / ϑ * Real.log n := by
  have hS := H.hS
  have hT := H.w501820
  have w713276 : sc.ω.S.Nonempty := by
    rcases Finset.eq_empty_or_nonempty sc.ω.S with he | w713276
    · have h1 := sc.ω.w654244
      rw [he, Finset.sum_empty] at h1
      norm_num at h1
    · exact w713276
  obtain ⟨P, hP⟩ := w713276
  have w726002 : sc.lo ≤ sc.Y := (sc.w694196 P hP).1.trans (sc.w694196 P hP).2
  have w646872 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le H.w398418 hT
  have h2 : Real.log ((h * sc.T) ^ w849719 C₀ K) ≤ Real.log sc.Y :=
    Real.log_le_log (by positivity) (hS.w406919.trans w726002)
  rw [Real.log_pow] at h2
  have h3 : Real.log sc.T ≤ Real.log (h * sc.T) :=
    Real.log_le_log (by linarith) (le_mul_of_one_le_left (by linarith) H.w398418)
  have hc : (1 : ℝ) ≤ w849719 C₀ K := by
    have := (w124261 C₀ K).1
    exact_mod_cast (show 1 ≤ w849719 C₀ K by omega)
  have w977972 : Real.log (h * sc.T) ≤ w849719 C₀ K * Real.log (h * sc.T) :=
    le_mul_of_one_le_left (Real.log_nonneg w646872) hc
  have h4 : Real.log sc.T ≤ B * Real.log x := by linarith [hS.w771002]
  have hx0 : 0 ≤ Real.log x := Real.log_nonneg H.w740938
  have h5 : ϑ * Real.log x ≤ Real.log n := by
    have := Real.log_le_log (Real.rpow_pos_of_pos (by linarith [H.w740938]) ϑ) H.hxn
    rwa [Real.log_rpow (by linarith [H.w740938])] at this
  have w911673 : B * Real.log x ≤ |B| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self B) hx0
  have w370961 := H.w370961
  have h7 : |B| * Real.log x ≤ |B| / ϑ * Real.log n :=
    calc |B| * Real.log x = |B| / ϑ * (ϑ * Real.log x) := by field_simp
      _ ≤ |B| / ϑ * Real.log n := mul_le_mul_of_nonneg_left h5 (div_nonneg (abs_nonneg B) w370961.le)
  linarith

theorem v045555 : 0 < ε := by rw [H.hε]; exact Real.rpow_pos_of_pos H.w054410 _

theorem w478043 : ε ≤ 1 := by
  rw [H.hε]; exact Real.rpow_le_one_of_one_le_of_nonpos H.w098468 (by linarith [H.hC₀])

theorem w963856 : 1 ≤ ε⁻¹ := (one_le_inv₀ H.v045555).mpr H.w478043

theorem w137635 : 0 < (n : ℝ) ^ (-C₀) := Real.rpow_pos_of_pos H.w054410 _

theorem w510436 : (n : ℝ) ^ (-C₀) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos H.w098468 (by linarith [H.hC₀])

theorem w022297 : ((n : ℝ) ^ (-C₀))⁻¹ ≤ (n : ℝ) ^ ⌈C₀⌉₊ := by
  rw [Real.rpow_neg H.w054410.le, inv_inv, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le H.w098468 (Nat.le_ceil C₀)

theorem w090123 : ε = ((n : ℝ) ^ (-C₀) / (n : ℝ) ^ 4) ^ 2 := by
  have hn := H.w054410
  have e1 : ((n : ℝ) ^ (-C₀)) ^ 2 = (n : ℝ) ^ (-C₀ * 2) := by
    rw [Real.rpow_mul hn.le, Real.rpow_two]
  have e2 : ((n : ℝ) ^ 4) ^ 2 = (n : ℝ) ^ (8 : ℝ) := by
    rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  rw [H.hε, div_pow, e1, e2, ← Real.rpow_sub hn]
  congr 1; ring

theorem w573798 : Real.log ε⁻¹ = (2 * C₀ + 8) * Real.log n := by
  rw [Real.log_inv, H.hε, Real.log_rpow H.w054410]; ring

theorem w156874 : ε⁻¹ ^ 2 ≤ κ := by rw [H.hκ]; exact Nat.le_ceil _

theorem w996954 : (1 : ℝ) ≤ κ := (one_le_pow₀ H.w963856).trans H.w156874

theorem w746985 : (κ : ℝ) ≤ 2 * ε⁻¹ ^ 2 := by
  have h1 : (κ : ℝ) < ε⁻¹ ^ 2 + 1 := by
    rw [H.hκ]; exact Nat.ceil_lt_add_one (by have := H.w963856; positivity)
  have h2 : (1 : ℝ) ≤ ε⁻¹ ^ 2 := one_le_pow₀ H.w963856
  linarith

theorem w156019 : ε⁻¹ ^ 2 * (n : ℝ) ^ 4 ≤ (n : ℝ) ^ w986759 C₀ := by
  have hr := H.w137635
  have w143865 : (n : ℝ) ≠ 0 := H.w054410.ne'
  have e : ∀ ρ : ℝ, ρ ≠ 0 → (((ρ / (n : ℝ) ^ 4) ^ 2)⁻¹) ^ 2 * (n : ℝ) ^ 4 = (n : ℝ) ^ 20 * ρ⁻¹ ^ 4 := by
    intro ρ hρ; field_simp
  have hri : 0 ≤ ((n : ℝ) ^ (-C₀))⁻¹ := inv_nonneg.mpr hr.le
  calc ε⁻¹ ^ 2 * (n : ℝ) ^ 4 = (n : ℝ) ^ 20 * ((n : ℝ) ^ (-C₀))⁻¹ ^ 4 := by rw [H.w090123, e _ hr.ne']
    _ ≤ (n : ℝ) ^ 20 * ((n : ℝ) ^ ⌈C₀⌉₊) ^ 4 := by
      gcongr
      exact H.w022297
    _ = (n : ℝ) ^ w986759 C₀ := by rw [w986759, ← pow_mul]; ring

theorem w503649 : Real.log ((κ : ℝ) * n) ≤ (4 * C₀ + 18) * Real.log n := by
  have w578897 := H.w996954
  have he0 : ε⁻¹ ≠ 0 := inv_ne_zero H.v045555.ne'
  have h1 : Real.log ((κ : ℝ) * n) ≤ Real.log (2 * ε⁻¹ ^ 2 * n) :=
    Real.log_le_log (mul_pos (by linarith) H.w054410) (mul_le_mul_of_nonneg_right H.w746985 H.w054410.le)
  have e1 : Real.log (2 * ε⁻¹ ^ 2 * n) = Real.log 2 + 2 * Real.log ε⁻¹ + Real.log n := by
    rw [Real.log_mul (mul_ne_zero two_ne_zero (pow_ne_zero 2 he0)) H.w054410.ne',
      Real.log_mul two_ne_zero (pow_ne_zero 2 he0), Real.log_pow]
    push_cast; ring
  have h2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by linarith [H.hn3])
  rw [e1, H.w573798] at h1
  nlinarith

theorem w945996 : Real.log w625294 + n + Real.log ((κ : ℝ) * n) ≤ w225737 C₀ w915899 * n * Real.log n := by
  have h1 := H.w503649
  have hl := H.w779671
  have hn := H.w098468
  have w271105 : Real.log w625294 ≤ |w915899| * n * Real.log n :=
    H.w271105.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self w915899) H.w054410.le)
      (by linarith))
  have a1 : (n : ℝ) ≤ n * Real.log n := by nlinarith
  have a2 : Real.log n ≤ n * Real.log n := by nlinarith
  have a3 : (4 * C₀ + 18) * Real.log n ≤ (4 * C₀ + 18) * (n * Real.log n) :=
    mul_le_mul_of_nonneg_left a2 (by linarith [H.hC₀])
  have e : w225737 C₀ w915899 * n * Real.log n =
      |w915899| * n * Real.log n + n * Real.log n + (4 * C₀ + 18) * (n * Real.log n) := by
    unfold w225737; ring
  rw [e]; linarith

end w306008

end w920300.Base.w013444
