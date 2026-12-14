module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import P.M12326

@[expose] public section

namespace w920300.v850939

open Real Filter

noncomputable def w870789 (h₀ x : ℝ) : ℝ := Real.log x / ⌈x ^ h₀ * Real.log x⌉₊

theorem w713584 {h₀ b : ℝ} (hh₀ : 0 < h₀) (hb : 0 < b) : ∀ᶠ x : ℝ in atTop,
    1 < x ∧ x ^ (-(h₀ + 1)) ≤ w870789 h₀ x ∧ w870789 h₀ x ≤ x ^ (-h₀) ∧ w870789 h₀ x ≤ b ∧
      1 ≤ ⌈x ^ h₀ * Real.log x⌉₊ ∧ (⌈x ^ h₀ * Real.log x⌉₊ : ℝ) ≤ x ^ (h₀ + 1) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
    w743103 2 h₀ (h₀ + 1) 1 (by linarith),
    (tendsto_rpow_neg_atTop hh₀).eventually (gt_mem_nhds hb)] with x h1 hL h2 hb'
  have hx0 : 0 < x := by linarith
  have hxh : 1 ≤ x ^ h₀ := Real.one_le_rpow h1.le hh₀.le
  rw [pow_one] at h2
  have w424931 : w870789 h₀ x = Real.log x / ⌈x ^ h₀ * Real.log x⌉₊ := rfl
  set L := Real.log x with w842274
  set P := x ^ h₀ * L with hP
  have hP1 : 1 ≤ P := by rw [hP]; nlinarith
  have hn : P ≤ (⌈P⌉₊ : ℝ) := Nat.le_ceil P
  have hn' : (⌈P⌉₊ : ℝ) < P + 1 := Nat.ceil_lt_add_one (by linarith)
  have hnpos : (0 : ℝ) < ⌈P⌉₊ := by linarith
  have w974735 : (⌈P⌉₊ : ℝ) ≤ x ^ (h₀ + 1) := by linarith
  have hneg : x ^ (-h₀) = 1 / x ^ h₀ := by rw [Real.rpow_neg hx0.le, one_div]
  have hneg1 : x ^ (-(h₀ + 1)) = 1 / x ^ (h₀ + 1) := by rw [Real.rpow_neg hx0.le, one_div]
  have w986481 : 0 < x ^ (h₀ + 1) := Real.rpow_pos_of_pos hx0 _
  have w369661 : 0 < x ^ h₀ := Real.rpow_pos_of_pos hx0 _
  have w262360 : 0 ≤ L := by linarith
  have hle : w870789 h₀ x ≤ x ^ (-h₀) := by
    rw [w424931, hneg]
    calc L / (⌈P⌉₊ : ℝ) ≤ L / P := div_le_div_of_nonneg_left w262360 (by linarith) hn
      _ = 1 / x ^ h₀ := by rw [hP]; field_simp
  refine ⟨h1, ?_, hle, le_trans hle hb'.le, Nat.one_le_ceil_iff.2 (by linarith), w974735⟩
  rw [w424931, hneg1]
  calc 1 / x ^ (h₀ + 1) ≤ L / x ^ (h₀ + 1) := div_le_div_of_nonneg_right hL w986481.le
    _ ≤ L / (⌈P⌉₊ : ℝ) := div_le_div_of_nonneg_left w262360 hnpos w974735

theorem w755427 {d β a' h₀ w189078 c : ℝ} (hβ : 0 < β) (hd : 0 ≤ d) (w190810 : 0 ≤ w189078)
    (hc : 3 * |a'| + 5 ≤ c) (hh₀ : 0 < h₀) : ∀ᶠ x : ℝ in atTop, ∀ N : ℝ, 2 * x ^ (|a'| + 1) ≤ N →
      N ≤ 4 * x ^ (|a'| + 1) + 4 →
      d * (Real.log x / β + 1) ≤ x ∧ d * (Real.log x / β + 1) ≤ N ∧
      d * (Real.log x / β + 1) * N ^ 2 * (1 + w189078) * (2 * Real.log x * x ^ a' + 1) ≤
        x ^ (3 * |a'| + h₀ + 8) ∧
      d * (Real.log x / β + 1) * N ^ 2 * (1 + w189078) * x ^ a' ≤ x ^ c ∧
      Real.log x / x + (1 + d * (Real.log x / β + 1) * w189078) / Real.sqrt x ≤ 1 := by
  set a := |a'| with ha
  have ha0 : 0 ≤ a := abs_nonneg a'
  set D := d / β + d with hD
  have hD0 : 0 ≤ D := add_nonneg (div_nonneg hd hβ.le) hd
  filter_upwards [eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
    w379004 D 1 one_pos,
    w743103 (192 * D * (1 + w189078)) (3 * a + 2) (3 * a + h₀ + 8) 2 (by linarith),
    w743103 (64 * D * (1 + w189078)) (3 * a + 2) c 1 (by linarith),
    w379004 2 1 one_pos,
    w379004 (2 + 2 * D * w189078) (1 / 2) (by norm_num)] with x h1 hL hM h3 h4 h5 w911673
  intro N hN1 hN2
  have hx0 : 0 < x := by linarith
  rw [Real.rpow_one] at hM h5
  simp only [pow_one] at h4
  set L := Real.log x with w842274
  have w262360 : 0 ≤ L := by linarith
  have w625586 : d * (L / β + 1) ≤ D * L := by
    have e : d * (L / β + 1) = d / β * L + d := by ring
    rw [e, hD]; nlinarith [le_mul_of_one_le_right hd hL]
  have w646646 : 0 ≤ d * (L / β + 1) := mul_nonneg hd (by have := div_nonneg w262360 hβ.le; linarith)
  have hxa : 1 ≤ x ^ a := Real.one_le_rpow h1.le ha0
  have w682630 : x ≤ x ^ (a + 1) := by
    have := Real.rpow_le_rpow_of_exponent_le h1.le (by linarith : (1 : ℝ) ≤ a + 1)
    rwa [Real.rpow_one] at this
  have w424831 : N ≤ 8 * x ^ (a + 1) := by linarith
  have w595136 : 0 ≤ N := by linarith
  have w193780 : N ^ 2 ≤ 64 * (x ^ (a + 1) * x ^ (a + 1)) := by nlinarith
  have w322756 : x ^ a' ≤ x ^ a := Real.rpow_le_rpow_of_exponent_le h1.le (le_abs_self a')
  have w932470 : 0 ≤ x ^ a' := Real.rpow_nonneg hx0.le a'
  have w462571 : x ^ (3 * a + 2) = x ^ (a + 1) * x ^ (a + 1) * x ^ a := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 1; ring
  have hDL : 0 ≤ D * L := mul_nonneg hD0 w262360
  have w597482 : 0 ≤ 64 * (x ^ (a + 1) * x ^ (a + 1)) := by nlinarith
  have e1 : d * (L / β + 1) * N ^ 2 ≤ D * L * (64 * (x ^ (a + 1) * x ^ (a + 1))) :=
    mul_le_mul w625586 w193780 (sq_nonneg N) hDL
  have w359052 : 0 ≤ 1 + w189078 := by linarith
  have w221876 : 0 ≤ D * L * (64 * (x ^ (a + 1) * x ^ (a + 1))) * (1 + w189078) :=
    mul_nonneg (mul_nonneg hDL w597482) w359052
  have e2 : d * (L / β + 1) * N ^ 2 * (1 + w189078) ≤
      D * L * (64 * (x ^ (a + 1) * x ^ (a + 1))) * (1 + w189078) :=
    mul_le_mul_of_nonneg_right e1 w359052
  have w694113 : 2 * L * x ^ a' + 1 ≤ 3 * L * x ^ a := by
    nlinarith [mul_le_mul_of_nonneg_left w322756 (by linarith : (0 : ℝ) ≤ 2 * L),
      mul_le_mul hL hxa zero_le_one w262360]
  refine ⟨by linarith, by linarith, ?_, ?_, ?_⟩
  · calc d * (L / β + 1) * N ^ 2 * (1 + w189078) * (2 * L * x ^ a' + 1)
        ≤ D * L * (64 * (x ^ (a + 1) * x ^ (a + 1))) * (1 + w189078) * (3 * L * x ^ a) :=
          mul_le_mul e2 w694113 (by positivity) w221876
      _ = 192 * D * (1 + w189078) * (x ^ (3 * a + 2) * L ^ 2) := by rw [w462571]; ring
      _ ≤ _ := h3
  · calc d * (L / β + 1) * N ^ 2 * (1 + w189078) * x ^ a'
        ≤ D * L * (64 * (x ^ (a + 1) * x ^ (a + 1))) * (1 + w189078) * x ^ a :=
          mul_le_mul e2 w322756 w932470 w221876
      _ = 64 * D * (1 + w189078) * (x ^ (3 * a + 2) * L) := by rw [w462571]; ring
      _ ≤ _ := h4
  · have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
    have hA : L / x ≤ 1 / 2 := by rw [div_le_iff₀ hx0]; linarith
    have w006444 : d * (L / β + 1) * w189078 ≤ D * L * w189078 := mul_le_mul_of_nonneg_right w625586 w190810
    have w134881 : 0 ≤ D * w189078 := mul_nonneg hD0 w190810
    rw [← Real.sqrt_eq_rpow] at w911673
    have hB : (1 + d * (L / β + 1) * w189078) / Real.sqrt x ≤ 1 / 2 := by
      have e : (2 + 2 * D * w189078) * L = 2 * L + 2 * (D * L * w189078) := by ring
      rw [div_le_iff₀ hs]; linarith
    linarith

theorem w662859 {A ε δ w189078 K d c : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4) (hδ : 0 < δ)
    (hc : |A| + 3 ≤ c) :
    ∀ᶠ x : ℝ in atTop,
      4 * Real.log x * (x ^ (-(A + 2)) + 1 / x ^ c) ≤ x ^ (-A) ∧
      K ≤ ε * Real.log x ∧ d * w189078 * Real.log x ≤ δ / 2 * x ^ ε ∧ Real.log x ^ 2 ≤ x ^ ε ∧
      (⌈x ^ ε⌉₊ : ℝ) ≤ x ^ (0.9 : ℝ) ∧ 1 ≤ Real.log x := by
  have w883192 : ε < (0.9 : ℝ) := by norm_num; linarith
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (K / ε)),
    w743103 8 (-(A + 2)) (-A) 1 (by linarith),
    w379004 (2 * d * w189078 / δ) ε hε,
    w743103 1 0 ε 2 hε,
    w743103 2 ε (0.9 : ℝ) 0 w883192] with x h1 hL w376869 hdc hsq h2
  have hx0 : 0 < x := by linarith
  have w831488 : 1 ≤ Real.log x := le_trans (le_max_left _ _) hL
  have hLK : K / ε ≤ Real.log x := le_trans (le_max_right _ _) hL
  simp only [pow_one, pow_zero, mul_one, Real.rpow_zero, one_mul] at w376869 hsq h2
  refine ⟨?_, ?_, ?_, hsq, ?_, w831488⟩
  · have hc' : 1 / x ^ c ≤ x ^ (-(A + 2)) := by
      rw [one_div, ← Real.rpow_neg hx0.le]
      exact Real.rpow_le_rpow_of_exponent_le h1.le (by linarith [le_abs_self A])
    have w262360 : 0 ≤ 4 * Real.log x := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hc' w262360]
  · calc K = ε * (K / ε) := by field_simp
      _ ≤ ε * Real.log x := by gcongr
  · have e : d * w189078 * Real.log x = δ / 2 * (2 * d * w189078 / δ * Real.log x) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hdc (by positivity)
  · have hxe : 1 ≤ x ^ ε := Real.one_le_rpow h1.le hε.le
    have := Nat.ceil_lt_add_one (Real.rpow_nonneg hx0.le ε)
    linarith

theorem w032269 {B d : ℝ} {c c' : ℕ} (hc : 3 ≤ c) (hd : 0 ≤ d) : ∀ᶠ x : ℝ in atTop,
    x ^ 2 ≤ Real.log ⌈Real.exp (x ^ 2)⌉₊ ∧ Real.log ⌈Real.exp (x ^ 2)⌉₊ ≤ 2 * x ^ 2 ∧
    d * Real.log ⌈Real.exp (x ^ 2)⌉₊ ≤ x ^ c ∧
    ∀ Y h : ℝ, Real.log Y ≤ B * Real.log x → 0 < h → h ≤ x ^ B →
      Y ^ ⌈x⌉₊ * (h * x ^ c) ^ c' ≤ ⌈Real.exp (x ^ 2)⌉₊ ∧
      10 * d * Y ^ ⌈x⌉₊ ≤ ((x ^ c) ^ (4 * c + 4))⁻¹ * ⌈Real.exp (x ^ 2)⌉₊ := by
  set K : ℝ := |B| + (c' : ℝ) * (|B| + (c : ℝ)) + 1 + ((4 * c + 4 : ℕ) : ℝ) * (c : ℝ) with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  filter_upwards [eventually_ge_atTop (max 1 (10 * d)),
    w379004 (2 * |B| + 2 * K) 1 one_pos, eventually_ge_atTop (2 * d)]
    with x hx w619423 w258008
  have h1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have w754179 : 10 * d ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  rw [Real.rpow_one] at w619423
  have hxL : x = Real.exp (Real.log x) := (Real.exp_log hx0).symm
  set L := Real.log x with w842274
  have w262360 : 0 ≤ L := Real.log_nonneg h1
  set E := Real.exp (x ^ 2) with hE
  set Q : ℝ := (⌈E⌉₊ : ℝ) with hQ
  have w089491 : E ≤ Q := Nat.le_ceil E
  have w015511 : Q < E + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have w076856 : 0 < E := Real.exp_pos _
  have w307765 : 0 < Q := by linarith
  have w800715 : x ^ 2 ≤ Real.log Q := by
    have := Real.log_le_log w076856 w089491; rwa [hE, Real.log_exp] at this
  have w238992 : 2 ≤ E := by
    have := Real.add_one_le_exp (x ^ 2); have : 1 ≤ x ^ 2 := one_le_pow₀ h1; linarith
  have w974735 : Real.log Q ≤ 2 * x ^ 2 := by
    have w376242 : Q ≤ Real.exp (2 * x ^ 2) := by
      rw [show 2 * x ^ 2 = x ^ 2 + x ^ 2 by ring, Real.exp_add, ← hE]
      have := mul_le_mul_of_nonneg_right w238992 w076856.le; linarith
    have := Real.log_le_log w307765 w376242; rwa [Real.log_exp] at this
  have hx3 : x ^ 3 ≤ x ^ c := pow_le_pow_right₀ h1 hc
  have hdl : d * Real.log Q ≤ x ^ c := by
    have := mul_le_mul_of_nonneg_left w974735 hd
    have := mul_le_mul_of_nonneg_right w258008 (sq_nonneg x)
    have e : x ^ 3 = x * x ^ 2 := by ring
    linarith
  refine ⟨w800715, w974735, hdl, ?_⟩
  intro Y h hY w767044 w659220
  have w044970 : 0 ≤ |B| * L := mul_nonneg (abs_nonneg B) w262360
  have w574889 : |Y| ≤ Real.exp (|B| * L) := by
    rcases le_or_gt |Y| 1 with w722820 | w722820
    · exact le_trans w722820 (Real.one_le_exp w044970)
    · have hpos : 0 < |Y| := by linarith
      rw [← Real.exp_log hpos, Real.log_abs]
      exact Real.exp_le_exp.2 (le_trans hY (mul_le_mul_of_nonneg_right (le_abs_self B) w262360))
  have hn1 : (⌈x⌉₊ : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx0.le).le
  have hA1 : Y ^ ⌈x⌉₊ ≤ Real.exp (|B| * L * (x + 1)) := by
    calc Y ^ ⌈x⌉₊ ≤ |Y ^ ⌈x⌉₊| := le_abs_self _
      _ = |Y| ^ ⌈x⌉₊ := abs_pow Y _
      _ ≤ Real.exp (|B| * L) ^ ⌈x⌉₊ := pow_le_pow_left₀ (abs_nonneg Y) w574889 _
      _ = Real.exp ((⌈x⌉₊ : ℝ) * (|B| * L)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (|B| * L * (x + 1)) := by
        apply Real.exp_le_exp.2
        linarith [mul_le_mul_of_nonneg_right hn1 w044970]
  have hxc : x ^ c = Real.exp ((c : ℝ) * L) := by
    rw [Real.exp_nat_mul, ← hxL]
  have hhx : h * x ^ c ≤ Real.exp ((|B| + (c : ℝ)) * L) := by
    have hh' : h ≤ Real.exp (|B| * L) := by
      calc h ≤ x ^ B := w659220
        _ = Real.exp (L * B) := Real.rpow_def_of_pos hx0 B
        _ ≤ Real.exp (|B| * L) := Real.exp_le_exp.2
            (by linarith [mul_le_mul_of_nonneg_right (le_abs_self B) w262360])
    rw [hxc, add_mul, Real.exp_add]
    exact mul_le_mul_of_nonneg_right hh' (Real.exp_pos _).le
  have w270960 : (h * x ^ c) ^ c' ≤ Real.exp ((c' : ℝ) * ((|B| + (c : ℝ)) * L)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (mul_pos w767044 (pow_pos hx0 c)).le hhx c'
  have w779527 : (2 * |B| + 2 * K) * L = 2 * |B| * L + 2 * (K * L) := by ring
  have w482950 : 2 * |B| * L ≤ x := by linarith [mul_nonneg hK0 w262360]
  have hKL : 2 * K * L ≤ x := by linarith [mul_nonneg hK0 w262360]
  have w459039 : 2 * |B| * L * x ≤ x * x := mul_le_mul_of_nonneg_right w482950 hx0.le
  have w367924 : x ≤ x * x := by linarith [mul_le_mul_of_nonneg_left h1 hx0.le]
  have hc0 : (0 : ℝ) ≤ ((4 * c + 4 : ℕ) : ℝ) * (c : ℝ) := by positivity
  have w911698 : (0 : ℝ) ≤ (c' : ℝ) * (|B| + (c : ℝ)) := by positivity
  have w979360 : (|B| + (c' : ℝ) * (|B| + (c : ℝ))) * L ≤ K * L :=
    mul_le_mul_of_nonneg_right (by rw [hK]; linarith) w262360
  have G2 : (1 + |B| + ((4 * c + 4 : ℕ) : ℝ) * (c : ℝ)) * L ≤ K * L :=
    mul_le_mul_of_nonneg_right (by rw [hK]; linarith) w262360
  constructor
  · calc Y ^ ⌈x⌉₊ * (h * x ^ c) ^ c'
        ≤ Real.exp (|B| * L * (x + 1)) * Real.exp ((c' : ℝ) * ((|B| + (c : ℝ)) * L)) :=
          mul_le_mul hA1 w270960 (pow_nonneg (mul_pos w767044 (pow_pos hx0 c)).le c') (Real.exp_pos _).le
      _ = Real.exp (|B| * L * (x + 1) + (c' : ℝ) * ((|B| + (c : ℝ)) * L)) :=
          (Real.exp_add _ _).symm
      _ ≤ E := Real.exp_le_exp.2 (by linarith)
      _ ≤ Q := w089491
  · have hX : 0 < (x ^ c) ^ (4 * c + 4) := pow_pos (pow_pos hx0 c) _
    rw [inv_mul_eq_div, le_div_iff₀ hX]
    have hXe : (x ^ c) ^ (4 * c + 4) = Real.exp (((4 * c + 4 : ℕ) : ℝ) * ((c : ℝ) * L)) := by
      rw [hxc, ← Real.exp_nat_mul]
    have w747106 : 10 * d ≤ Real.exp L := by rw [← hxL]; exact w754179
    have w948063 : 10 * d * Y ^ ⌈x⌉₊ ≤ Real.exp L * Real.exp (|B| * L * (x + 1)) :=
      le_trans (mul_le_mul_of_nonneg_left hA1 (by linarith))
        (mul_le_mul_of_nonneg_right w747106 (Real.exp_pos _).le)
    calc 10 * d * Y ^ ⌈x⌉₊ * (x ^ c) ^ (4 * c + 4)
        ≤ Real.exp L * Real.exp (|B| * L * (x + 1)) * (x ^ c) ^ (4 * c + 4) :=
          mul_le_mul_of_nonneg_right w948063 hX.le
      _ = Real.exp (L + |B| * L * (x + 1) + ((4 * c + 4 : ℕ) : ℝ) * ((c : ℝ) * L)) := by
          rw [hXe, ← Real.exp_add, ← Real.exp_add]
      _ ≤ E := Real.exp_le_exp.2 (by linarith)
      _ ≤ Q := w089491

end w920300.v850939
