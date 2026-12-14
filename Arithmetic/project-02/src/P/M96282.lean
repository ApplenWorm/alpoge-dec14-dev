import P.M60780

noncomputable section

open PowerSeries Finset

namespace w439130.w705092.w541206.v228379.w644346

open w031966

variable {R : Type} [CommRing R] {ν : RingSeminorm R} {r : ℝ}

private theorem w232471 (N : ℕ) : w604323 ν r N (0 : PowerSeries R) = 0 := by
  simp [w604323]

private theorem w982428 (hr : 0 ≤ r) (N : ℕ) {p q : PowerSeries R}
    (hp : constantCoeff p = 0) (hq : constantCoeff q = 0) :
    w604323 ν r (N + 1) (p * q) ≤ w604323 ν r N p * w604323 ν r N q := by
  obtain ⟨p', rfl⟩ := X_dvd_iff.mpr hp
  obtain ⟨q', rfl⟩ := X_dvd_iff.mpr hq
  rw [show X * p' * (X * q') = X * (X * (p' * q')) by ring, w935129]
  cases N with
  | zero =>
    have h0 : ∀ s : PowerSeries R, w604323 ν r 0 (X * s) = 0 := fun s => by
      simp [w604323, coeff_zero_X_mul]
    rw [h0, h0]; simp
  | succ N =>
    rw [w935129, w935129, w935129]
    calc r * (r * w604323 ν r N (p' * q'))
        ≤ r * (r * (w604323 ν r N p' * w604323 ν r N q')) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (w038792 (ν := ν) hr N p' q') hr) hr
      _ = r * w604323 ν r N p' * (r * w604323 ν r N q') := by ring

private theorem w006514 (hr : 0 ≤ r) (N : ℕ) {p q : PowerSeries R} {x y : ℝ}
    (hp : w604323 ν r N (p - 1) ≤ x) (hq : w604323 ν r N (q - 1) ≤ y) :
    w604323 ν r N (p * q - 1) ≤ (1 + x) * (1 + y) - 1 := by
  have h0p := w529091 (ν := ν) hr N (p - 1)
  have h0q := w529091 (ν := ν) hr N (q - 1)
  have e : p * q - 1 = (p - 1) * (q - 1) + (p - 1) + (q - 1) := by ring
  have h1 := w988222 (ν := ν) hr N ((p - 1) * (q - 1) + (p - 1)) (q - 1)
  have h2 := w988222 (ν := ν) hr N ((p - 1) * (q - 1)) (p - 1)
  have h3 := w038792 (ν := ν) hr N (p - 1) (q - 1)
  have hx : 0 ≤ x := h0p.trans hp
  have h4 := mul_le_mul hp hq h0q hx
  rw [e]
  linarith

private theorem w241288 (hr : 0 ≤ r) (N : ℕ) {p : PowerSeries R} {x : ℝ}
    (hp : w604323 ν r N (p - 1) ≤ x) (n : ℕ) : w604323 ν r N (p ^ n - 1) ≤ (1 + x) ^ n - 1 := by
  induction n with
  | zero => simp [w232471]
  | succ n ih =>
    rw [pow_succ]
    have := w006514 (ν := ν) hr N ih hp
    calc w604323 ν r N (p ^ n * p - 1) ≤ (1 + ((1 + x) ^ n - 1)) * (1 + x) - 1 := this
      _ = (1 + x) ^ (n + 1) - 1 := by ring

private theorem w887439 {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (hn : 2 * n * x ≤ 1) : (1 + x) ^ n ≤ 1 + 2 * n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at hn ⊢
    have h1 : 2 * n * x ≤ 1 := by nlinarith
    have := ih h1
    rw [pow_succ]
    nlinarith

private theorem w926763 {q : ℝ} (w190203 : 0 ≤ q) (hq : q ≤ 1 / 2) (n : ℕ) :
    ∑ k ∈ range n, q ^ (k + 1) ≤ 2 * q := by
  have key : ∀ n : ℕ, ∑ k ∈ range n, q ^ (k + 1) ≤ 2 * q - 2 * q ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      have h1 : 0 ≤ q ^ (n + 1) := pow_nonneg w190203 _
      have h2 : q ^ (n + 1 + 1) = q * q ^ (n + 1) := by ring
      nlinarith
  have := key n
  have : 0 ≤ q ^ (n + 1) := pow_nonneg w190203 _
  linarith

private theorem w856122 (W : PowerSeries R) {m k : ℕ} (h : m < k) : coeff m ((X * W) ^ k) = 0 := by
  rw [mul_pow, coeff_X_pow_mul']
  split_ifs with h'
  · omega
  · rfl

theorem w062536 (ν : RingSeminorm R) (hν : ν 1 ≤ 1) {a : ℕ} (ha : 0 < a) {t : R}
    (hat : (a : R) * t = 1) {T M B : ℝ} (hT : ν t ≤ T) (w857782 : 1 ≤ T) (hM : 1 ≤ M) (hB : 1 ≤ B)
    {W E : PowerSeries R} (hW : constantCoeff W = 1) (hE : ∀ k, ν (coeff k E) ≤ M * B ^ k)
    (heq : ∀ n, coeff n (W ^ a) = coeff n (∑ k ∈ range (n + 1), C (coeff k E) * (X * W) ^ k)) (N : ℕ) :
    w604323 ν (1 / (32 * a ^ 2 * T ^ 2 * M * B)) N (W - 1) ≤ 1 / 2 := by
  have w350689 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have w404670 : 0 < T := by linarith
  have w646646 : 0 < M := by linarith
  have hB0 : 0 < B := by linarith
  have w728137 : (1 : ℝ) ≤ a ^ 2 * T ^ 2 * M :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ w350689) (one_le_pow₀ w857782)) hM
  obtain ⟨r, w125413⟩ : ∃ r : ℝ, r = 1 / (32 * a ^ 2 * T ^ 2 * M * B) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [w125413]; positivity
  obtain ⟨η, w086375⟩ : ∃ η : ℝ, η = 1 / (4 * a ^ 2 * T) := ⟨_, rfl⟩
  have w458178 : 0 < η := by rw [w086375]; positivity
  have w404379 : (1 : ℝ) ≤ a * T := one_le_mul_of_one_le_of_one_le w350689 w857782
  have w527486 : η ≤ 1 / 2 := by
    rw [w086375, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have w200222 : 2 * a * η ≤ 1 := by
    rw [w086375, mul_one_div, div_le_one (by positivity)]
    nlinarith
  have w589269 : 2 * B * r ≤ 1 / 2 := by
    rw [w125413, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨x, w366543⟩ : ∃ x, x = W - 1 := ⟨_, rfl⟩
  have hx0 : constantCoeff x = 0 := by rw [w366543]; simp [hW]
  have he0 : coeff 0 E = 1 := by
    have h := heq 0
    rw [sum_range_one, pow_zero, mul_one, coeff_zero_C, coeff_zero_eq_constantCoeff_apply, map_pow, hW,
      one_pow] at h
    exact h.symm
  obtain ⟨S, w457018⟩ : ∃ S, S = ∑ j ∈ range a, (W ^ j - 1) := ⟨_, rfl⟩
  have hS0 : constantCoeff S = 0 := by rw [w457018]; simp [hW]
  have w759487 : C (a : R) * x = (W ^ a - 1) - x * S := by
    rw [← geom_sum_mul W a, w457018, sum_sub_distrib, sum_const, card_range, w366543, map_natCast, nsmul_eq_mul,
      mul_one]
    ring
  have hsum : ∀ m n', m ≤ n' → coeff m (∑ k ∈ range n', C (coeff (k + 1) E) * (X * W) ^ (k + 1)) =
      coeff m (∑ k ∈ range m, C (coeff (k + 1) E) * (X * W) ^ (k + 1)) := by
    intro m n' hn'
    rw [map_sum, map_sum]
    symm
    apply sum_subset (range_subset_range.mpr hn')
    intro k _ hk'
    rw [coeff_C_mul, w856122 W (by simp at hk'; omega), mul_zero]
  have w129200 : ∀ n, ∀ m ≤ n + 1, coeff m x =
      coeff m (C t * (∑ k ∈ range (n + 1), C (coeff (k + 1) E) * (X * W) ^ (k + 1) - x * S)) := by
    intro n m hm
    have hG : coeff m (∑ k ∈ range (n + 1), C (coeff (k + 1) E) * (X * W) ^ (k + 1)) = coeff m (W ^ a - 1) := by
      rw [hsum m (n + 1) hm, map_sub, heq m, sum_range_succ', pow_zero, mul_one, he0, map_one, map_add, add_sub_cancel_right]
    have w303391 := congrArg (coeff m) w759487
    rw [coeff_C_mul, map_sub] at w303391
    rw [coeff_C_mul, map_sub, hG, ← w303391, ← mul_assoc, mul_comm t, hat, one_mul]
  have key : ∀ n, w604323 ν r n x ≤ η := by
    intro n
    induction n with
    | zero =>
      rw [w604323, sum_range_one, pow_zero, mul_one, coeff_zero_eq_constantCoeff_apply, hx0, map_zero]
      exact w458178.le
    | succ n ih =>
      have w041106 : w604323 ν r n W ≤ 2 := by
        have h1 := w988222 (ν := ν) hr0.le n 1 x
        rw [show (1 : PowerSeries R) + x = W by rw [w366543]; ring] at h1
        have h2 := w632746 (ν := ν) (r := r) hν n
        linarith
      have hSn : w604323 ν r n S ≤ 1 / (2 * T) := by
        have h1 := w098995 (ν := ν) hr0.le n (range a) (fun j => W ^ j - 1)
        have h2 : ∀ j ∈ range a, w604323 ν r n (W ^ j - 1) ≤ 2 * a * η := by
          intro j hj
          have h3 := w241288 (ν := ν) hr0.le n (p := W) (x := η) (by rw [← w366543]; exact ih) j
          have w462571 : (1 + η) ^ j ≤ (1 + η) ^ a := pow_le_pow_right₀ (by linarith) (mem_range.mp hj).le
          have hb := w887439 w458178.le a w200222
          linarith
        calc w604323 ν r n S ≤ ∑ j ∈ range a, w604323 ν r n (W ^ j - 1) := by rw [w457018]; exact h1
          _ ≤ ∑ j ∈ range a, 2 * a * η := sum_le_sum h2
          _ = a * (2 * a * η) := by rw [sum_const, card_range, nsmul_eq_mul]
          _ = 1 / (2 * T) := by rw [w086375]; field_simp; ring
      have hxS : w604323 ν r (n + 1) (x * S) ≤ η * (1 / (2 * T)) :=
        (w982428 (ν := ν) hr0.le n hx0 hS0).trans
          (mul_le_mul ih hSn (w529091 (ν := ν) hr0.le n S) w458178.le)
      have w875819 : w604323 ν r (n + 1) (∑ k ∈ range (n + 1), C (coeff (k + 1) E) * (X * W) ^ (k + 1)) ≤
          4 * M * B * r := by
        calc _ ≤ ∑ k ∈ range (n + 1), w604323 ν r (n + 1) (C (coeff (k + 1) E) * (X * W) ^ (k + 1)) :=
              w098995 (ν := ν) hr0.le _ _ _
          _ ≤ ∑ k ∈ range (n + 1), M * (2 * B * r) ^ (k + 1) := by
              apply sum_le_sum
              intro k _
              have h1 := w713995 (ν := ν) hr0.le (n + 1) (coeff (k + 1) E) ((X * W) ^ (k + 1))
              have h2 := w584756 (ν := ν) hr0.le n (j := k + 1) (by omega) (W ^ (k + 1))
              rw [← mul_pow] at h2
              have h3 := w641173 (ν := ν) hν hr0.le n (k + 1) W
              have h4 : w604323 ν r n W ^ (k + 1) ≤ 2 ^ (k + 1) :=
                pow_le_pow_left₀ (w529091 (ν := ν) hr0.le n W) w041106 _
              have w911673 : 0 ≤ w604323 ν r (n + 1) ((X * W) ^ (k + 1)) := w529091 (ν := ν) hr0.le _ _
              calc w604323 ν r (n + 1) (C (coeff (k + 1) E) * (X * W) ^ (k + 1))
                  ≤ ν (coeff (k + 1) E) * w604323 ν r (n + 1) ((X * W) ^ (k + 1)) := h1
                _ ≤ (M * B ^ (k + 1)) * (r ^ (k + 1) * 2 ^ (k + 1)) :=
                    mul_le_mul (hE (k + 1))
                      (h2.trans (mul_le_mul_of_nonneg_left (h3.trans h4) (pow_nonneg hr0.le _))) w911673
                      (by positivity)
                _ = M * (2 * B * r) ^ (k + 1) := by ring
          _ = M * ∑ k ∈ range (n + 1), (2 * B * r) ^ (k + 1) := by rw [mul_sum]
          _ ≤ M * (2 * (2 * B * r)) :=
              mul_le_mul_of_nonneg_left (w926763 (by positivity) w589269 _) w646646.le
          _ = 4 * M * B * r := by ring
      have w424931 : w604323 ν r (n + 1) x ≤ T * (4 * M * B * r + η * (1 / (2 * T))) := by
        rw [w096327 (ν := ν) (w129200 n)]
        calc _ ≤ ν t * w604323 ν r (n + 1)
                (∑ k ∈ range (n + 1), C (coeff (k + 1) E) * (X * W) ^ (k + 1) - x * S) :=
              w713995 (ν := ν) hr0.le _ _ _
          _ ≤ T * (w604323 ν r (n + 1) (∑ k ∈ range (n + 1), C (coeff (k + 1) E) * (X * W) ^ (k + 1)) +
                w604323 ν r (n + 1) (x * S)) :=
              mul_le_mul hT (w028618 (ν := ν) hr0.le _ _ _) (w529091 (ν := ν) hr0.le _ _) w404670.le
          _ ≤ T * (4 * M * B * r + η * (1 / (2 * T))) :=
              mul_le_mul_of_nonneg_left (add_le_add w875819 hxS) w404670.le
      have w107972 : T * (4 * M * B * r + η * (1 / (2 * T))) = η := by
        rw [w125413, w086375]; field_simp; ring
      linarith
  rw [← w125413, ← w366543]
  exact (key N).trans w527486

end w439130.w705092.w541206.v228379.w644346
