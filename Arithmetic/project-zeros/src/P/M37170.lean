module
public import P.M88918
public import Mathlib.Algebra.Order.Ring.Pow

@[expose] public section

noncomputable section
namespace w883580.w825613.w175802

theorem w070049 {om : ℕ → ℝ} (h : ∀ i, 0 ≤ om i) (i : ℕ) :
    v384309 1 0 om i = (w742702 1 om i + 2 * om i + om (i + 1)) / 4 := by
  have hp : 0 ≤ w742702 1 om i := by
    cases i with
    | zero => rw [w201473]; linarith [h 0, le_max_left (1 : ℝ) 0]
    | succ k => rw [w283546]; exact h k
  have h0 := h i
  have h1 := h (i + 1)
  simp only [v384309, w321511, w136937, sub_zero]
  rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

def w059667 (N : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => v872073 1 0 N k - v872073 1 0 N (k + 1)

theorem w375762 (N k : ℕ) : 0 ≤ w059667 N k := by
  cases k with
  | zero => simp [w059667]
  | succ k => exact sub_nonneg.2 (w333601 le_rfl N (Nat.le_succ k))

theorem w059266 (N k : ℕ) :
    w059667 (N + 1) (k + 1) = (w059667 N k + 2 * w059667 N (k + 1) + w059667 N (k + 1 + 1)) / 4 := by
  have hn := w536109 1 0 N
  simp only [w059667, w011464]
  rw [w070049 hn, w070049 hn, w283546]
  cases k with
  | zero => simp only [w059667, w201473]; rw [max_eq_left zero_le_one]; ring
  | succ m => simp only [w059667, w283546]; ring

def w612953 (L : ℕ) : ℝ := 1 - 2 / ((L : ℝ) + 2) ^ 2

def w181221 (L k : ℕ) : ℝ := ((k : ℝ) + 1) * ((L : ℝ) + 1 - k)

def w924041 (L N k : ℕ) : ℝ := 1 - (k : ℝ) / L - w612953 L ^ N * w181221 L k / ((L : ℝ) + 1)

theorem w690367 (L : ℕ) : 0 ≤ w612953 L := by
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  rw [w612953, sub_nonneg, div_le_one (by positivity)]
  nlinarith

theorem w342241 {L k : ℕ} (hk : k ≤ L + 1) : 0 ≤ w181221 L k := by
  have : (k : ℝ) ≤ L + 1 := by exact_mod_cast hk
  exact mul_nonneg (by positivity) (by linarith)

theorem w723572 (L k : ℕ) : 4 * w181221 L k ≤ ((L : ℝ) + 2) ^ 2 := by
  simp only [w181221]
  nlinarith [sq_nonneg ((L : ℝ) - 2 * k)]

theorem w827121 (L k : ℕ) : w181221 L k + 2 * w181221 L (k + 1) + w181221 L (k + 1 + 1) = 4 * w181221 L (k + 1) - 2 := by
  simp only [w181221]; push_cast; ring

theorem w483842 (L N k : ℕ) : w612953 L ^ N * (w181221 L (k + 1) - 1 / 2) ≤ w612953 L ^ (N + 1) * w181221 L (k + 1) := by
  have hw : 2 / ((L : ℝ) + 2) ^ 2 * w181221 L (k + 1) ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [w723572 L (k + 1)]
  have hr : w612953 L * w181221 L (k + 1) = w181221 L (k + 1) - 2 / ((L : ℝ) + 2) ^ 2 * w181221 L (k + 1) := by
    unfold w612953; ring
  have hp := pow_nonneg (w690367 L) N
  calc w612953 L ^ N * (w181221 L (k + 1) - 1 / 2) ≤ w612953 L ^ N * (w612953 L * w181221 L (k + 1)) :=
        mul_le_mul_of_nonneg_left (by rw [hr]; linarith) hp
    _ = w612953 L ^ (N + 1) * w181221 L (k + 1) := by rw [pow_succ]; ring

theorem w865332 (L : ℕ) (hL : 1 ≤ L) (N k : ℕ) (hk : k ≤ L + 1) : w924041 L N k ≤ w059667 N k := by
  have w262360 : (0 : ℝ) < L := by exact_mod_cast hL
  have w831488 : (0 : ℝ) < (L : ℝ) + 1 := by linarith
  induction N generalizing k with
  | zero =>
    cases k with
    | zero =>
      have := div_nonneg (w342241 hk) w831488.le
      simp only [w924041, w059667, pow_zero, one_mul, Nat.cast_zero, zero_div, sub_zero]
      linarith
    | succ k =>
      have hk' : (k : ℝ) + 1 ≤ L + 1 := by exact_mod_cast hk
      have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have key : 1 - ((k + 1 : ℕ) : ℝ) / L ≤ w181221 L (k + 1) / ((L : ℝ) + 1) := by
        rw [le_div_iff₀ w831488, one_sub_div w262360.ne', div_mul_eq_mul_div, div_le_iff₀ w262360]
        simp only [w181221]
        push_cast
        nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ k + 1 by linarith) w262360.le)
          (show (0 : ℝ) ≤ L + 1 - (k + 1) by linarith)]
      have hg : w059667 0 (k + 1) = 0 := by simp [w059667, w659204]
      rw [hg]
      simp only [w924041, pow_zero, one_mul]
      linarith
  | succ N ih =>
    cases k with
    | zero =>
      have := div_nonneg (mul_nonneg (pow_nonneg (w690367 L) (N + 1)) (w342241 (Nat.zero_le (L + 1))))
        w831488.le
      simp only [w924041, w059667, Nat.cast_zero, zero_div, sub_zero]
      linarith
    | succ k =>
      rcases Nat.lt_or_ge k L with w394241 | w394241
      · have i0 := ih k (by omega)
        have w674330 := ih (k + 1) (by omega)
        have w399631 := ih (k + 1 + 1) (by omega)
        have avg : (w924041 L N k + 2 * w924041 L N (k + 1) + w924041 L N (k + 1 + 1)) / 4 =
            1 - ((k + 1 : ℕ) : ℝ) / L - w612953 L ^ N * (w181221 L (k + 1) - 1 / 2) / ((L : ℝ) + 1) := by
          have hw := w827121 L k
          simp only [w924041]
          push_cast
          linear_combination (-(w612953 L ^ N) / 4 / ((L : ℝ) + 1)) * hw
        have st := div_le_div_of_nonneg_right (w483842 L N k) w831488.le
        rw [w059266]
        simp only [w924041]
        linarith
      · have w145475 : (k : ℝ) = L := by exact_mod_cast le_antisymm (by omega) w394241
        have hw : w181221 L (k + 1) = 0 := by simp only [w181221]; push_cast; rw [w145475]; ring
        have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ)  : ℝ) / L := by
          rw [le_div_iff₀ w262360]; push_cast; linarith
        have := w375762 (N + 1) (k        + 1)
        simp only [w924041, hw, mul_zero, zero_div, sub_zero]
        linarith

theorem w743340 (L : ℕ) : w612953 L ^ ((L + 2) ^ 3) * (1 + 2 * ((L : ℝ) + 2)) ≤ 1 := by
  set M : ℝ := (L : ℝ) + 2 with hM
  have hM2 : 2 ≤ M := by have : (0 : ℝ) ≤ L := Nat.cast_nonneg L; linarith
  set x : ℝ := 2 / M ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one (by positivity)]; nlinarith
  have hr : w612953 L = 1 - x := rfl
  have w374197 : (((L + 2) ^ 3 : ℕ) : ℝ) * x = 2 * M := by
    have w646646 : M ≠ 0 := (by linarith : (0 : ℝ) < M).ne'
    rw [hx]; push_cast; rw [← hM]
    first | (field_simp; ring) | field_simp
  have w581103 : 1 + (((L + 2) ^ 3 : ℕ) : ℝ) * x ≤ (1 + x) ^ ((L + 2) ^ 3) := one_add_mul_le_pow (by linarith) _
  have w728137 : (1 - x) ^ ((L + 2) ^ 3) * (1 + x) ^ ((L + 2) ^ 3) ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith)
  rw [hr]
  calc (1 - x) ^ ((L + 2) ^ 3) * (1 + 2 * M) = (1 - x) ^ ((L + 2) ^ 3) * (1 + (((L + 2) ^ 3 : ℕ) : ℝ) * x) := by
        rw [w374197]
    _ ≤ (1 - x) ^ ((L + 2) ^ 3) * (1 + x) ^ ((L + 2) ^ 3) :=
        mul_le_mul_of_nonneg_left w581103 (pow_nonneg (by linarith) _)
    _ ≤ 1 := w728137

theorem w200856 (j : ℕ) {i : ℕ} (hi : i < j) :
    1 / 2 ≤ v872073 1 0 ((4 * j + 2) ^ 3) i - v872073 1 0 ((4 * j + 2) ^ 3) (i + 1) := by
  have hL : 1 ≤ 4 * j := by omega
  have h := w865332 (4 * j) hL ((4 * j + 2) ^ 3) (i + 1) (by omega)
  have hg : w059667 ((4 * j + 2) ^ 3) (i + 1) = v872073 1 0 ((4 * j + 2) ^ 3) i - v872073 1 0 ((4 * j + 2) ^ 3) (i + 1) :=
    rfl
  rw [← hg]
  refine le_trans ?_ h
  simp only [w924041]
  have hb := w743340 (4 * j)
  have hp := pow_nonneg (w690367 (4 * j)) ((4 * j + 2) ^ 3)
  have hw := w723572 (4 * j) (i + 1)
  have hj : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hij : (i : ℝ) + 1 ≤ j := by exact_mod_cast hi
  have hL' : ((4 * j : ℕ) : ℝ) = 4 * j := by norm_num
  rw [hL'] at hb hw ⊢
  set r := w612953 (4 * j) ^ ((4 * j + 2) ^ 3) with hr
  set w := w181221 (4 * j) (i + 1) with w381514
  have a1 : r * (4 * j + 2) ^ 2 ≤ 4 * j + 1 := by
    have hM : (0 : ℝ) < 1 + 2 * (4 * j + 2) := by positivity
    have h2 := mul_le_mul_of_nonneg_left hb (sq_nonneg ((4 : ℝ) * j + 2))
    have : r * (4 * j + 2) ^ 2 * (1 + 2 * (4 * j + 2)) ≤ (4 * j + 1) * (1 + 2 * (4 * j + 2)) := by
      nlinarith
    exact le_of_mul_le_mul_right this hM
  have a2 : r * w ≤ r * (4 * j + 2) ^ 2 / 4 := by nlinarith
  have t2 : r * w / (4 * j + 1) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have t1 : ((i + 1 : ℕ) : ℝ) / (4 * j) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 4 * j)]
    push_cast
    linarith
  linarith
end w883580.w825613.w175802
