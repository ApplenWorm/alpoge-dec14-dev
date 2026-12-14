module
public import P.M08064

@[expose] public section

noncomputable section
namespace w883580.v088177

open w883580.w825613

def w968142 (γ e : ℝ) : ℕ := w678774 γ e + 2

def w249097 (γ e : ℝ) (i : ℕ) : ℝ := (w968142 γ e : ℝ) ^ 2 - ((i : ℝ) + 1 / 2) ^ 2

def w526041 (γ e : ℝ) : ℝ := 1 - 1 / (2 * (w968142 γ e : ℝ) ^ 2)

namespace v910554

theorem w776361 {a b : ℝ} (h : b ≤ a) : max a 0 - max b 0 ≤ a - b := by
  have h1 : max a 0 ≤ max b 0 + (a - b) :=
    max_le (by linarith [le_max_left b 0]) (by linarith [le_max_right b 0])
  linarith

theorem w414110 (γ e : ℝ) (N : ℕ) : v872073 γ e (N + 1) = v384309 γ e (v872073 γ e N) :=
  Function.iterate_succ_apply' (v384309 γ e) N 0

theorem w332552 {γ e : ℝ} {om w506945 : ℕ → ℝ} (h : om ≤ w506945) (i : ℕ) :
    v384309 γ e w506945 i - v384309 γ e om i ≤
      ((w506945 (i - 1) - om (i - 1)) + 2 * (w506945 i - om i) + (w506945 (i + 1) - om (i + 1))) / 4 := by
  have hp : w742702 γ w506945 i - w742702 γ om i = w506945 (i - 1) - om (i - 1) := by
    unfold w742702
    split_ifs with hi
    · subst hi
      simp
    · rfl
  have hX : w321511 γ e w506945 i - w321511 γ e om i ≤ ((w506945 (i - 1) - om (i - 1)) + (w506945 i - om i)) / 2 := by
    unfold w321511
    have h1 := h i
    have h2 := h (i - 1)
    have := w776361 (a := (w742702 γ w506945 i + w506945 i) / 2 - e) (b := (w742702 γ om i + om i) / 2 - e)
      (by linarith)
    linarith
  have hY : w136937 e w506945 i - w136937 e om i ≤ ((w506945 i - om i) + (w506945 (i + 1) - om (i + 1))) / 2 := by
    unfold w136937
    have h1 := h i
    have h2 := h (i + 1)
    have := w776361 (a := (w506945 i + w506945 (i + 1)) / 2 - e) (b := (om i + om (i + 1)) / 2 - e)
      (by linarith)
    linarith
  unfold v384309
  linarith

theorem w387497 (γ e : ℝ) : (w968142 γ e : ℝ) = w678774 γ e + 2 := by
  simp only [w968142, Nat.cast_add, Nat.cast_ofNat]

theorem w950950 (γ e : ℝ) (i : ℕ) : w249097 γ e i ≤ (w968142 γ e : ℝ) ^ 2 := by
  simp only [w249097]
  nlinarith [sq_nonneg ((i : ℝ) + 1 / 2)]

theorem w013219 {γ e : ℝ} {i : ℕ} (hi : i ≤ w678774 γ e + 1) : 0 ≤ w249097 γ e i := by
  simp only [w249097, w387497]
  have hi' : (i : ℝ) ≤ w678774 γ e + 1 := by exact_mod_cast hi
  have h1 : (i : ℝ) + 1 / 2 ≤ w678774 γ e + 2 := by linarith
  have h2 : (0 : ℝ) ≤ (i : ℝ) + 1 / 2 := by positivity
  nlinarith [mul_le_mul h1 h1 h2 (by positivity : (0 : ℝ) ≤ w678774 γ e + 2)]

theorem w589867 {γ e : ℝ} {i : ℕ} (hi : i ≤ w678774 γ e) : 1 ≤ w249097 γ e i := by
  simp only [w249097, w387497]
  have hi' : (i : ℝ) ≤ w678774 γ e := by exact_mod_cast hi
  have h1 : (i : ℝ) + 1 / 2 ≤ w678774 γ e + 1 / 2 := by linarith
  have h2 : (0 : ℝ) ≤ (i : ℝ) + 1 / 2 := by positivity
  have h0 : (0 : ℝ) ≤ w678774 γ e := by positivity
  nlinarith [mul_le_mul h1 h1 h2 (by positivity : (0 : ℝ) ≤ w678774 γ e + 1 / 2)]

theorem w385387 (γ e : ℝ) (i : ℕ) :
    (w249097 γ e (i - 1) + 2 * w249097 γ e i + w249097 γ e (i + 1)) / 4 =
      w249097 γ e i - 1 / 2 := by
  rcases i with _ | i
  · simp only [w249097, zero_tsub, zero_add, Nat.cast_zero, Nat.cast_one]
    ring
  · simp only [w249097, Nat.add_sub_cancel]
    push_cast
    ring

theorem w208167 (γ e : ℝ) : 0 ≤ w526041 γ e := by
  simp only [w526041, w387497]
  have h0 : (0 : ℝ) ≤ w678774 γ e := by positivity
  have : 1 / (2 * ((w678774 γ e : ℝ) + 2) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  linarith

theorem w655902 (γ e : ℝ) (i : ℕ) :
    w249097 γ e i - 1 / 2 ≤ w526041 γ e * w249097 γ e i := by
  have hM : 0 < (w968142 γ e : ℝ) ^ 2 := by
    rw [w387497]
    positivity
  have hle := w950950 γ e i
  have w157548 : w249097 γ e i / (2 * (w968142 γ e : ℝ) ^ 2) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have heq : w526041 γ e * w249097 γ e i =
      w249097 γ e i - w249097 γ e i / (2 * (w968142 γ e : ℝ) ^ 2) := by
    simp only [w526041]
    ring
  linarith

theorem w711830 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) (n : ℕ) :
    ∀ i : ℕ, i ≤ w678774 γ e + 1 →
      w385179 γ e i - v872073 γ e n i ≤ γ ^ 2 / (8 * e) * w526041 γ e ^ n * w249097 γ e i := by
  have hK : 0 ≤ γ ^ 2 / (8 * e) := div_nonneg (sq_nonneg γ) (by positivity)
  have hρ := w208167 γ e
  induction n with
  | zero =>
    intro i hi
    by_cases hib : w678774 γ e ≤ i
    · rw [w638682 hib, w130083 hγ he 0 hib, sub_self]
      exact mul_nonneg (mul_nonneg hK (pow_nonneg hρ 0)) (w013219 hi)
    · push_neg at hib
      have w907166 : v872073 γ e 0 i = 0 := rfl
      rw [w907166, sub_zero, pow_zero, mul_one]
      have hsq := w684386 hγ he i
      have hm : max (γ - 4 * e * i) 0 ≤ γ := max_le (by nlinarith [Nat.cast_nonneg (α := ℝ) i]) hγ
      have w304552 : (max (γ - 4 * e * i) 0) ^ 2 ≤ γ ^ 2 := pow_le_pow_left₀ (le_max_right _ _) hm 2
      have hfix : w385179 γ e i ≤ γ ^ 2 / (8 * e) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      exact le_trans hfix (le_mul_of_one_le_right hK (w589867 hib.le))
  | succ n ih =>
    intro i hi
    by_cases hib : w678774 γ e ≤ i
    · rw [w638682 hib, w130083 hγ he (n + 1) hib, sub_self]
      exact mul_nonneg (mul_nonneg hK (pow_nonneg hρ _)) (w013219 hi)
    · push_neg at hib
      have ht := w332552 (γ := γ) (e := e) (w654089 hγ he n) i
      rw [w165548 hγ he] at ht
      rw [w414110]
      have h1 := ih (i - 1) (by omega)
      have h2 := ih i (by omega)
      have h3 := ih (i + 1) (by omega)
      have hm := w385387 γ e i
      have hr := w655902 γ e i
      have w112004 : 0 ≤ γ ^ 2 / (8 * e) * w526041 γ e ^ n := mul_nonneg hK (pow_nonneg hρ n)
      calc w385179 γ e i - v384309 γ e (v872073 γ e n) i
          ≤ ((w385179 γ e (i - 1) - v872073 γ e n (i - 1)) + 2 * (w385179 γ e i - v872073 γ e n i) +
              (w385179 γ e (i + 1) - v872073 γ e n (i + 1))) / 4 := ht
        _ ≤ (γ ^ 2 / (8 * e) * w526041 γ e ^ n * w249097 γ e (i - 1) +
              2 * (γ ^ 2 / (8 * e) * w526041 γ e ^ n * w249097 γ e i) +
              γ ^ 2 / (8 * e) * w526041 γ e ^ n * w249097 γ e (i + 1)) / 4 := by linarith
        _ = γ ^ 2 / (8 * e) * w526041 γ e ^ n *
              ((w249097 γ e (i - 1) + 2 * w249097 γ e i + w249097 γ e (i + 1)) / 4) := by ring
        _ = γ ^ 2 / (8 * e) * w526041 γ e ^ n * (w249097 γ e i - 1 / 2) := by rw [hm]
        _ ≤ γ ^ 2 / (8 * e) * w526041 γ e ^ n * (w526041 γ e * w249097 γ e i) :=
            mul_le_mul_of_nonneg_left hr w112004
        _ = γ ^ 2 / (8 * e) * w526041 γ e ^ (n + 1) * w249097 γ e i := by ring

end v910554

open v910554

theorem w178149 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) (n : ℕ) {i : ℕ}
    (hi : i ≤ w678774 γ e) :
    w385179 γ e i - v872073 γ e n i ≤ γ ^ 2 / (8 * e) * w526041 γ e ^ n * w249097 γ e i :=
  w711830 hγ he n i (by omega)

def w492865 (B : ℕ) : ℕ := ⌈2 * ((B : ℝ) + 4) ^ 2 * Real.log (24 * ((B : ℝ) + 4) ^ 4)⌉₊

namespace v910554

theorem w414717 {B : ℕ} (hB : 2 ≤ B) {e γ : ℝ} (he : e = 1 / (2 * B + 2)) (w528902 : 0 ≤ γ)
    (w775557 : γ / (4 * e) ≤ ((B : ℝ) + 5) / 2) {n : ℕ} (hn : w492865 B ≤ n) :
    w526041 γ e ^ n ≤ (24 * ((B : ℝ) + 4) ^ 4)⁻¹ := by
  have he0 : 0 < e := by rw [he]; positivity
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  set P : ℝ := (B : ℝ) + 4 with hP
  set N : ℝ := (w968142 γ e : ℝ) with w902749
  have w285842 : N = w678774 γ e + 2 := w387497 γ e
  have hb : (w678774 γ e : ℝ) ≤ γ / (4 * e) + 1 / 2 := by
    unfold w678774
    exact Nat.floor_le (by have := div_nonneg w528902 (by positivity : (0 : ℝ) ≤ 4 * e); linarith)
  have w595136 : 0 < N := by rw [w285842]; positivity
  have w003307 : N ≤ P := by rw [w285842, hP]; linarith
  have w346919 : N ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (by linarith) w003307 2
  set x : ℝ := 1 / (2 * N ^ 2) with hx
  have w287166 : 0 < 2 * N ^ 2 := mul_pos two_pos (pow_pos w595136 2)
  have hx0 : 0 < x := by rw [hx]; exact div_pos one_pos w287166
  have hρ : w526041 γ e = 1 - x := by simp only [w526041, hx, w902749]
  have w401770 : 0 ≤ 1 - x := hρ ▸ w208167 γ e
  have w123418 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have w462571 : (1 - x) ^ n ≤ Real.exp (-x) ^ n := pow_le_pow_left₀ w401770 w123418 n
  rw [← Real.exp_nat_mul] at w462571
  have w368823 : (1 : ℝ) ≤ 24 * P ^ 4 := by
    have : (1 : ℝ) ≤ P ^ 4 := one_le_pow₀ (by linarith)
    linarith
  have w262360 : 0 ≤ Real.log (24 * P ^ 4) := Real.log_nonneg w368823
  have hr : 2 * P ^ 2 * Real.log (24 * P ^ 4) ≤ (n : ℝ) := by
    have h1 := Nat.le_ceil (2 * P ^ 2 * Real.log (24 * P ^ 4))
    have h2 : (w492865 B : ℝ) ≤ n := by exact_mod_cast hn
    unfold w492865 at h2
    rw [← hP] at h2
    linarith
  have hL : Real.log (24 * P ^ 4) ≤ n * x := by
    rw [hx, mul_one_div, le_div_iff₀ w287166]
    nlinarith [mul_le_mul_of_nonneg_left w346919 w262360]
  have w354342 : Real.exp (n * -x) ≤ Real.exp (-Real.log (24 * P ^ 4)) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_neg, Real.exp_log (by positivity)] at w354342
  rw [hρ]
  exact le_trans w462571 w354342

theorem w688582 {B : ℕ} (hB : 2 ≤ B) {e γ : ℝ} (he : e = 1 / (2 * B + 2)) (w528902 : 0 ≤ γ)
    (hγ : γ ≤ 7 / 3) (w775557 : γ / (4 * e) ≤ ((B : ℝ) + 5) / 2) {n : ℕ} (hn : w492865 B ≤ n) {i : ℕ}
    (hi : i ≤ w678774 γ e) :
    γ ^ 2 * w526041 γ e ^ n * w249097 γ e i ≤ e ^ 2 := by
  have he0 : 0 < e := by rw [he]; positivity
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  set P : ℝ := (B : ℝ) + 4 with hP
  have w094430 : 0 < P := by rw [hP]; positivity
  have hR := w414717 hB he w528902 w775557 hn
  rw [← hP] at hR
  have w018247 : 0 ≤ w249097 γ e i := w013219 (by omega)
  have hb : (w678774 γ e : ℝ) ≤ γ / (4 * e) + 1 / 2 := by
    unfold w678774
    exact Nat.floor_le (by have := div_nonneg w528902 (by positivity : (0 : ℝ) ≤ 4 * e); linarith)
  have w003307 : (w968142 γ e : ℝ) ≤ P := by rw [w387497, hP]; linarith
  have w653643 : w249097 γ e i ≤ P ^ 2 :=
    le_trans (w950950 γ e i) (pow_le_pow_left₀ (by positivity) w003307 2)
  have s1 : γ ^ 2 * w526041 γ e ^ n * w249097 γ e i ≤ γ ^ 2 * (24 * P ^ 4)⁻¹ * P ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hR (sq_nonneg γ)) w653643 w018247 (by positivity)
  have s2 : γ ^ 2 * (24 * P ^ 4)⁻¹ * P ^ 2 = γ ^ 2 / (24 * P ^ 2) := by
    field_simp
  have w441559 : e ^ 2 = 1 / (2 * (B : ℝ) + 2) ^ 2 := by rw [he, div_pow, one_pow]
  have w624511 : γ ^ 2 / (24 * P ^ 2) ≤ e ^ 2 := by
    rw [w441559, div_le_div_iff₀ (by positivity) (by positivity)]
    have w884442 : γ ^ 2 ≤ 49 / 9 := by nlinarith
    have w376242 : (2 * (B : ℝ) + 2) ^ 2 ≤ 4 * P ^ 2 := by rw [hP]; nlinarith
    have := mul_le_mul_of_nonneg_right w884442 (sq_nonneg (2 * (B : ℝ) + 2))
    nlinarith [sq_nonneg P]
  linarith

end v910554

theorem w014137 {B : ℕ} (hB : 2 ≤ B) {e γ : ℝ} (he : e = 1 / (2 * B + 2)) (w528902 : 0 ≤ γ)
    (hγ : γ ≤ 7 / 3) (w775557 : γ / (4 * e) ≤ ((B : ℝ) + 5) / 2) {n : ℕ} (hn : w492865 B ≤ n) (i : ℕ) :
    (max (γ - 4 * e * (i + 1 / 2) - e) 0) ^ 2 ≤ 8 * e * v872073 γ e n i ∧
      8 * e * v872073 γ e n i ≤ (max (γ - 4 * e * i) 0) ^ 2 := by
  have he0 : 0 < e := by rw [he]; positivity
  have w955917 : 0 ≤ v872073 γ e n i := w808940 γ e n i
  refine ⟨?_, le_trans (mul_le_mul_of_nonneg_left (w654089 w528902 he0 n i) (by positivity))
    (w684386 w528902 he0 i)⟩
  have hsq := w539751 w528902 he0 i
  by_cases hae : γ - 4 * e * (i + 1 / 2) - e ≤ 0
  · rw [max_eq_right hae]
    nlinarith
  · push_neg at hae
    have ha : 0 ≤ γ - 4 * e * (i + 1 / 2) := by linarith
    rw [max_eq_left hae.le]
    rw [max_eq_left ha] at hsq
    by_cases hib : i ≤ w678774 γ e
    · have hr := w178149 w528902 he0 n hib
      have w351366 := w688582 hB he w528902 hγ w775557 hn hib
      have w701290 : 8 * e * (γ ^ 2 / (8 * e)) = γ ^ 2 := by field_simp
      have w376869 : 8 * e * (w385179 γ e i - v872073 γ e n i) ≤
          γ ^ 2 * w526041 γ e ^ n * w249097 γ e i := by
        calc 8 * e * (w385179 γ e i - v872073 γ e n i)
            ≤ 8 * e * (γ ^ 2 / (8 * e) * w526041 γ e ^ n * w249097 γ e i) :=
              mul_le_mul_of_nonneg_left hr (by positivity)
          _ = 8 * e * (γ ^ 2 / (8 * e)) * (w526041 γ e ^ n * w249097 γ e i) := by ring
          _ = γ ^ 2 * w526041 γ e ^ n * w249097 γ e i := by rw [w701290]; ring
      nlinarith [mul_nonneg he0.le hae.le]
    · push_neg at hib
      rw [w638682 hib.le, mul_zero] at hsq
      nlinarith

end w883580.v088177
