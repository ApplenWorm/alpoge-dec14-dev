module
public import P.M59017

@[expose] public section

noncomputable section
namespace w439130.v648205.w626428

namespace w780297

def w502595 {ι : Type*} (k : ℕ) (a : ℝ) (w718370 w097933 : Finset ι) (c : ι → ℝ) (p d : ι → ℕ) (s t : ℝ) : ℝ :=
  a * s ^ 2 * t ^ k + ∑ i ∈ w718370, c i * t ^ d i + ∑ i ∈ w097933, c i * s ^ p i * t ^ d i

theorem w112956 {σ Y : ℝ} (hσ : 0 < σ) (hY : 1 ≤ Y) (w943716 : σ ≤ Y) {k p j : ℕ} (hp : 1 ≤ p)
    (hpj : p + j ≤ k + 1) (w713276 : ¬ (p = 1 ∧ j = k)) :
    Y * ((2 * σ) ^ p * Y ^ j) ≤ 2 ^ p * (σ * (1 + σ)) * Y ^ k := by
  have w245841 : 0 ≤ Y ^ k := by positivity
  rcases Nat.lt_or_ge p 2 with h | h
  · obtain rfl : p = 1 := by omega
    have hj : j + 1 ≤ k := by omega
    have h1 : Y ^ (j + 1) ≤ Y ^ k := pow_le_pow_right₀ hY hj
    calc Y * ((2 * σ) ^ 1 * Y ^ j) = 2 * σ * Y ^ (j + 1) := by ring
      _ ≤ 2 * σ * Y ^ k := by gcongr
      _ ≤ 2 ^ 1 * (σ * (1 + σ)) * Y ^ k := by
        have h3 : 0 ≤ σ ^ 2 * Y ^ k := by positivity
        nlinarith [h3]
  · obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
    have hj : q + j + 1 ≤ k := by omega
    have h1 : σ ^ q ≤ Y ^ q := pow_le_pow_left₀ hσ.le w943716 q
    have h2 : Y ^ (q + j + 1) ≤ Y ^ k := pow_le_pow_right₀ hY hj
    calc Y * ((2 * σ) ^ (q + 2) * Y ^ j) = 2 ^ (q + 2) * σ ^ 2 * (σ ^ q * Y ^ (j + 1)) := by ring
      _ ≤ 2 ^ (q + 2) * σ ^ 2 * (Y ^ q * Y ^ (j + 1)) := by gcongr
      _ = 2 ^ (q + 2) * σ ^ 2 * Y ^ (q + j + 1) := by ring
      _ ≤ 2 ^ (q + 2) * σ ^ 2 * Y ^ k := by gcongr
      _ ≤ 2 ^ (q + 2) * (σ * (1 + σ)) * Y ^ k := by gcongr; nlinarith

theorem v537254 {ι : Type*} (k : ℕ) (a : ℝ) (ha : a ≠ 0) (w718370 w097933 : Finset ι) (c : ι → ℝ) (p d : ι → ℕ)
    (hSA : ∀ i ∈ w718370, c i ≠ 0) (hinj : Set.InjOn d w718370)
    (hSR : ∀ i ∈ w097933, 1 ≤ p i ∧ p i + d i ≤ k + 1 ∧ ¬ (p i = 1 ∧ d i = k)) {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (B σ G : ℝ) (s t : Fin 2 → ℝ), C ≤ B → C ≤ σ * B → σ ≤ B →
      G ≤ σ ^ 2 * B ^ k → 0 < s 0 * s 1 → 0 < t 0 * t 1 → (∀ i, σ ≤ |s i| ∧ |s i| ≤ 2 * σ ∧
        e * B ≤ |t i| ∧ e * |t i| ≤ B ∧ |w502595 k a w718370 w097933 c p d (s i) (t i)| ≤ G) →
      |s 0 - s 1| ≤ C * (G / (σ * B ^ k) + |t 0 - t 1| * σ / B) := by
  classical
  obtain ⟨ρ, hρ⟩ : ∃ x : ℝ, x = e ^ 2 := ⟨_, rfl⟩
  have w401770 : 0 < ρ := by rw [hρ]; positivity
  obtain ⟨w784683, w878625, hA⟩ := w841416 w718370 c d w401770 hSA hinj
  obtain ⟨w738794, w205450⟩ : ∃ x : ℝ, x = ∑ i ∈ w097933, |c i| * 2 ^ p i := ⟨_, rfl⟩
  obtain ⟨w614056, hKP⟩ : ∃ x : ℝ, x = ∑ i ∈ w097933, |c i| * p i * 2 ^ p i := ⟨_, rfl⟩
  obtain ⟨w547655, w416683⟩ : ∃ x : ℝ, x = ∑ i ∈ w097933, |c i| * d i * 2 ^ p i := ⟨_, rfl⟩
  obtain ⟨w783627, w552198⟩ : ∃ x : ℝ, x = 4 * k * |a| + max w784683 0 * (1 + 4 * |a| + w738794) + w547655 := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ x : ℝ, x = |a| * ρ ^ k := ⟨_, rfl⟩
  have ha0 : 0 < |a| := abs_pos.mpr ha
  have w262360 : 0 < L := by rw [hL]; positivity
  have w996108 : 0 ≤ w738794 := by rw [w205450]; exact Finset.sum_nonneg fun i _ => by positivity
  have w541107 : 0 ≤ w614056 := by rw [hKP]; exact Finset.sum_nonneg fun i _ => by positivity
  have w018561 : 0 ≤ w547655 := by rw [w416683]; exact Finset.sum_nonneg fun i _ => by positivity
  have w322362 : 0 ≤ max w784683 0 := le_max_right _ _
  have w789317 : 0 ≤ w783627 := by rw [w552198]; positivity
  have w190203 : 0 ≤ (w614056 + 2 + w783627) / L := by positivity
  refine ⟨2 + |w878625| + (w614056 + 2 + w783627) / L, by linarith [abs_nonneg w878625], ?_⟩
  intro B σ G s t hB w553526 hσ hG hs _ht w557215
  obtain ⟨C, hC⟩ : ∃ x : ℝ, x = 2 + |w878625| + (w614056 + 2 + w783627) / L := ⟨_, rfl⟩
  rw [← hC] at hB w553526 ⊢
  have w686387 : w614056 + 2 + w783627 ≤ C * L := by
    have h1 : (w614056 + 2 + w783627) / L * L = w614056 + 2 + w783627 := div_mul_cancel₀ _ w262360.ne'
    have h2 : 0 ≤ (2 + |w878625|) * L := by positivity
    rw [hC, add_mul, h1]; linarith
  have w221389 : 2 ≤ C := by rw [hC]; linarith [abs_nonneg w878625]
  have w364377 : w878625 ≤ C := by rw [hC]; linarith [le_abs_self w878625]
  obtain ⟨w070332, w871315, w230550, w211339, w961853⟩ := w557215 0
  obtain ⟨w863054, w644417, w072488, w213894, hv1⟩ := w557215 1
  have hB0 : 0 < B := by linarith
  have w732630 : 0 < σ := by
    by_contra hn
    rw [not_lt] at hn
    linarith [mul_le_mul_of_nonneg_right hn hB0.le]
  have he1 : e ≤ 1 := by
    have h1 : e * (e * B) ≤ B := le_trans (mul_le_mul_of_nonneg_left w230550 he.le) w211339
    by_contra hn
    rw [not_le] at hn
    have h3 : 1 < e * e := one_lt_mul_of_lt_of_le hn hn.le
    have h4 : B < (e * e) * B := lt_mul_of_one_lt_left hB0 h3
    rw [mul_assoc] at h4
    linarith
  obtain ⟨Y, hY⟩ : ∃ x : ℝ, x = B / e := ⟨_, rfl⟩
  have w166854 : B ≤ Y := by rw [hY, le_div_iff₀ he]; exact mul_le_of_le_one_right hB0.le he1
  have w597482 : 0 < Y := by linarith
  have w722820 : 1 ≤ Y := by linarith
  have w943716 : σ ≤ Y := by linarith
  have htY : ∀ i, |t i| ≤ Y := fun i => by
    rw [hY, le_div_iff₀ he]; linarith [(w557215 i).2.2.2.1]
  have w617311 : ∀ i, ρ * Y ≤ |t i| := fun i => by
    have h1 : ρ * Y = e * B := by rw [hρ, hY]; field_simp
    rw [h1]; exact (w557215 i).2.2.1
  have w917771 : C ≤ σ * Y := le_trans w553526 (mul_le_mul_of_nonneg_left w166854 w732630.le)
  have w299347 : C ≤ Y := le_trans hB w166854
  have w900041 : 1 + σ ≤ σ * Y := by
    have h2 : σ * 2 ≤ σ * Y := mul_le_mul_of_nonneg_left (by linarith) w732630.le
    linarith
  have w456857 : (1 + σ) * C ≤ 2 * (σ * Y) := by
    have h2 : σ * C ≤ σ * Y := mul_le_mul_of_nonneg_left w299347 w732630.le
    have h3 : (1 + σ) * C = C + σ * C := by ring
    linarith
  have w736210 : 0 ≤ G := le_trans (abs_nonneg _) w961853
  have w937673 : G ≤ σ ^ 2 * Y ^ k :=
    le_trans hG (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB0.le w166854 k) (by positivity))
  have hw1 : ∀ i ∈ w097933, Y * ((2 * σ) ^ p i * Y ^ d i) ≤ 2 ^ p i * (σ * (1 + σ)) * Y ^ k :=
    fun i hi => w112956 w732630 w722820 w943716 (hSR i hi).1 (hSR i hi).2.1 (hSR i hi).2.2
  have w503105 : ∀ i ∈ w097933, (2 * σ) ^ p i * Y ^ d i ≤ 2 ^ p i * σ ^ 2 * Y ^ k := fun i hi => by
    have h3 : 2 ^ p i * (σ * (1 + σ)) * Y ^ k ≤ Y * (2 ^ p i * σ ^ 2 * Y ^ k) := by
      have h4 : 0 ≤ (2 : ℝ) ^ p i * σ * Y ^ k := by positivity
      calc 2 ^ p i * (σ * (1 + σ)) * Y ^ k = (2 ^ p i * σ * Y ^ k) * (1 + σ) := by ring
        _ ≤ (2 ^ p i * σ * Y ^ k) * (σ * Y) := mul_le_mul_of_nonneg_left w900041 h4
        _ = Y * (2 ^ p i * σ ^ 2 * Y ^ k) := by ring
    exact le_of_mul_le_mul_left (le_trans (hw1 i hi) h3) w597482
  have w217862 : ∀ i, ∀ n : ℕ, |s i| ^ n ≤ (2 * σ) ^ n := fun i n =>
    pow_le_pow_left₀ (abs_nonneg _) (w557215 i).2.1 n
  have htp : ∀ i, ∀ n : ℕ, |t i| ^ n ≤ Y ^ n := fun i n => pow_le_pow_left₀ (abs_nonneg _) (htY i) n
  obtain ⟨w238084, hPR⟩ : ∃ x : ℝ, x = ∑ i ∈ w097933, c i * w695663 (s 0) (s 1) (p i) * t 0 ^ d i := ⟨_, rfl⟩
  obtain ⟨w272274, w556976⟩ : ∃ x : ℝ, x = ∑ i ∈ w718370, c i * w695663 (t 0) (t 1) (d i) := ⟨_, rfl⟩
  obtain ⟨w005243, hQR⟩ : ∃ x : ℝ, x = ∑ i ∈ w097933, c i * s 1 ^ p i * w695663 (t 0) (t 1) (d i) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ x : ℝ, x = a * (s 0 + s 1) * t 0 ^ k + w238084 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ x : ℝ, x = a * s 1 ^ 2 * w695663 (t 0) (t 1) k + w272274 + w005243 := ⟨_, rfl⟩
  have w759487 : w502595 k a w718370 w097933 c p d (s 0) (t 0) - w502595 k a w718370 w097933 c p d (s 1) (t 1) =
      (s 0 - s 1) * P + (t 0 - t 1) * Q := by
    have eA : ∑ i ∈ w718370, c i * t 0 ^ d i - ∑ i ∈ w718370, c i * t 1 ^ d i = (t 0 - t 1) * w272274 := by
      rw [← Finset.sum_sub_distrib, w556976, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination (c i) * w570014 (t 0) (t 1) (d i)
    have w316332 : ∑ i ∈ w097933, c i * s 0 ^ p i * t 0 ^ d i - ∑ i ∈ w097933, c i * s 1 ^ p i * t 1 ^ d i =
        (s 0 - s 1) * w238084 + (t 0 - t 1) * w005243 := by
      rw [← Finset.sum_sub_distrib, hPR, hQR, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination (c i * t 0 ^ d i) * w570014 (s 0) (s 1) (p i) +
        (c i * s 1 ^ p i) * w570014 (t 0) (t 1) (d i)
    have w717726 := w570014 (t 0) (t 1) k
    simp only [w502595]
    rw [hP, hQ]
    linear_combination eA + w316332 + (a * s 1 ^ 2) * w717726
  have w901003 : 2 * σ * Y * |w238084| ≤ w614056 * (σ * (1 + σ)) * Y ^ k := by
    have h1 : 2 * σ * Y * |w238084| ≤
        ∑ i ∈ w097933, 2 * σ * Y * (|c i| * |w695663 (s 0) (s 1) (p i)| * |t 0| ^ d i) := by
      rw [← Finset.mul_sum, hPR]
      refine mul_le_mul_of_nonneg_left
        (le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)) (by positivity)
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [abs_mul, abs_mul, abs_pow]
    refine le_trans h1 ?_
    rw [hKP, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hq := w122670 (w557215 0).2.1 (w557215 1).2.1 (p i)
    calc 2 * σ * Y * (|c i| * |w695663 (s 0) (s 1) (p i)| * |t 0| ^ d i)
        = |c i| * ((2 * σ) * |w695663 (s 0) (s 1) (p i)|) * (Y * |t 0| ^ d i) := by ring
      _ ≤ |c i| * (p i * (2 * σ) ^ p i) * (Y * Y ^ d i) := by
          gcongr
          exact htY 0
      _ = |c i| * p i * (Y * ((2 * σ) ^ p i * Y ^ d i)) := by ring
      _ ≤ |c i| * p i * (2 ^ p i * (σ * (1 + σ)) * Y ^ k) :=
          mul_le_mul_of_nonneg_left (hw1 i hi) (by positivity)
      _ = |c i| * p i * 2 ^ p i * (σ * (1 + σ)) * Y ^ k := by ring
  have w421803 : |w238084| ≤ L * σ * Y ^ k := by
    have hpos : 0 < 2 * σ * Y := by positivity
    have w245841 : 0 ≤ Y ^ k := by positivity
    have h1 : 2 * σ * Y * (C * |w238084|) ≤ 2 * σ * Y * (w614056 * σ * Y ^ k) := by
      calc 2 * σ * Y * (C * |w238084|) = C * (2 * σ * Y * |w238084|) := by ring
        _ ≤ C * (w614056 * (σ * (1 + σ)) * Y ^ k) := by gcongr
        _ = (w614056 * σ * Y ^ k) * ((1 + σ) * C) := by ring
        _ ≤ (w614056 * σ * Y ^ k) * (2 * (σ * Y)) := by gcongr
        _ = 2 * σ * Y * (w614056 * σ * Y ^ k) := by ring
    have h2 : C * |w238084| ≤ w614056 * σ * Y ^ k := le_of_mul_le_mul_left h1 hpos
    have h3 : w614056 * σ * Y ^ k ≤ (C * L) * σ * Y ^ k := by gcongr; linarith
    have h4 : C * |w238084| ≤ C * (L * σ * Y ^ k) := by linarith
    exact le_of_mul_le_mul_left h4 (by linarith)
  have hsub : ∀ x y : ℝ, |x - y| ≤ |x| + |y| := fun x y => by
    simpa [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)
  have hsum : |s 0 + s 1| = |s 0| + |s 1| := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_pos h1, abs_of_pos h2, abs_of_pos (by linarith)]
    · rw [abs_of_neg h1, abs_of_neg h2, abs_of_neg (by linarith)]; ring
  have w137697 : 2 * (L * σ * Y ^ k) ≤ |a * (s 0 + s 1) * t 0 ^ k| := by
    rw [abs_mul, abs_mul, abs_pow, hsum, hL]
    have h1 : (ρ * Y) ^ k ≤ |t 0| ^ k := pow_le_pow_left₀ (by positivity) (w617311 0) k
    have h2 : 2 * σ ≤ |s 0| + |s 1| := by linarith
    calc 2 * (|a| * ρ ^ k * σ * Y ^ k) = |a| * (2 * σ) * (ρ * Y) ^ k := by ring
      _ ≤ |a| * (|s 0| + |s 1|) * |t 0| ^ k := by gcongr
  have hPb : L * σ * Y ^ k ≤ |P| := by
    have h1 := abs_add_le P (-w238084)
    rw [abs_neg, show P + -w238084 = a * (s 0 + s 1) * t 0 ^ k by rw [hP]; ring] at h1
    linarith
  have hA1 : |∑ i ∈ w718370, c i * t 1 ^ d i| ≤ (1 + 4 * |a| + w738794) * (σ ^ 2 * Y ^ k) := by
    have hR1 : |∑ i ∈ w097933, c i * s 1 ^ p i * t 1 ^ d i| ≤ w738794 * (σ ^ 2 * Y ^ k) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      rw [w205450, Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [abs_mul, abs_mul, abs_pow, abs_pow]
      calc |c i| * |s 1| ^ p i * |t 1| ^ d i ≤ |c i| * ((2 * σ) ^ p i * Y ^ d i) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul (w217862 1 (p i)) (htp 1 (d i)) (by positivity)
              (by positivity)) (abs_nonneg _)
        _ ≤ |c i| * (2 ^ p i * σ ^ 2 * Y ^ k) := mul_le_mul_of_nonneg_left (w503105 i hi) (abs_nonneg _)
        _ = |c i| * 2 ^ p i * (σ ^ 2 * Y ^ k) := by ring
    have hM1 : |a * s 1 ^ 2 * t 1 ^ k| ≤ 4 * |a| * (σ ^ 2 * Y ^ k) := by
      rw [abs_mul, abs_mul, abs_pow, abs_pow]
      calc |a| * |s 1| ^ 2 * |t 1| ^ k ≤ |a| * (2 * σ) ^ 2 * Y ^ k :=
            mul_le_mul (mul_le_mul_of_nonneg_left (w217862 1 2) (abs_nonneg _)) (htp 1 k)
              (by positivity) (by positivity)
        _ = 4 * |a| * (σ ^ 2 * Y ^ k) := by ring
    have e1 : ∑ i ∈ w718370, c i * t 1 ^ d i =
        w502595 k a w718370 w097933 c p d (s 1) (t 1) - a * s 1 ^ 2 * t 1 ^ k -
        ∑ i ∈ w097933, c i * s 1 ^ p i * t 1 ^ d i := by
      simp only [w502595]; ring
    rw [e1]
    have h4 := hsub (w502595 k a w718370 w097933 c p d (s 1) (t 1) - a * s 1 ^ 2 * t 1 ^ k)
      (∑ i ∈ w097933, c i * s 1 ^ p i * t 1 ^ d i)
    have h5 := hsub (w502595 k a w718370 w097933 c p d (s 1) (t 1)) (a * s 1 ^ 2 * t 1 ^ k)
    linarith
  have hQb : Y * |Q| ≤ w783627 * (σ ^ 2 * Y ^ k) := by
    have w094685 : Y * |a * s 1 ^ 2 * w695663 (t 0) (t 1) k| ≤ 4 * k * |a| * (σ ^ 2 * Y ^ k) := by
      rw [abs_mul, abs_mul, abs_pow]
      have hq := w122670 (htY 0) (htY 1) k
      calc Y * (|a| * |s 1| ^ 2 * |w695663 (t 0) (t 1) k|)
          = |a| * |s 1| ^ 2 * (Y * |w695663 (t 0) (t 1) k|) := by ring
        _ ≤ |a| * (2 * σ) ^ 2 * (k * Y ^ k) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (w217862 1 2) (abs_nonneg _)) hq (by positivity)
              (by positivity)
        _ = 4 * k * |a| * (σ ^ 2 * Y ^ k) := by ring
    have w423175 : Y * |w272274| ≤ max w784683 0 * ((1 + 4 * |a| + w738794) * (σ ^ 2 * Y ^ k)) := by
      have h1 := hA Y (t 0) (t 1) (by linarith) (htY 0) (htY 1) (w617311 1)
      rw [← w556976] at h1
      calc Y * |w272274| ≤ w784683 * |∑ i ∈ w718370, c i * t 1 ^ d i| := h1
        _ ≤ max w784683 0 * |∑ i ∈ w718370, c i * t 1 ^ d i| :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
        _ ≤ max w784683 0 * ((1 + 4 * |a| + w738794) * (σ ^ 2 * Y ^ k)) := mul_le_mul_of_nonneg_left hA1 w322362
    have hq3 : Y * |w005243| ≤ w547655 * (σ ^ 2 * Y ^ k) := by
      rw [hQR, w416683, Finset.sum_mul]
      refine le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) w597482.le) ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [abs_mul, abs_mul, abs_pow]
      have hq := w122670 (htY 0) (htY 1) (d i)
      calc Y * (|c i| * |s 1| ^ p i * |w695663 (t 0) (t 1) (d i)|)
          = |c i| * |s 1| ^ p i * (Y * |w695663 (t 0) (t 1) (d i)|) := by ring
        _ ≤ |c i| * (2 * σ) ^ p i * (d i * Y ^ d i) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (w217862 1 (p i)) (abs_nonneg _)) hq (by positivity)
              (by positivity)
        _ = |c i| * d i * ((2 * σ) ^ p i * Y ^ d i) := by ring
        _ ≤ |c i| * d i * (2 ^ p i * σ ^ 2 * Y ^ k) :=
            mul_le_mul_of_nonneg_left (w503105 i hi) (by positivity)
        _ = |c i| * d i * 2 ^ p i * (σ ^ 2 * Y ^ k) := by ring
    have h4 : |Q| ≤ |a * s 1 ^ 2 * w695663 (t 0) (t 1) k| + |w272274| + |w005243| := by
      rw [hQ]
      linarith [abs_add_le (a * s 1 ^ 2 * w695663 (t 0) (t 1) k) w272274,
        abs_add_le (a * s 1 ^ 2 * w695663 (t 0) (t 1) k + w272274) w005243]
    have h5 := mul_le_mul_of_nonneg_left h4 w597482.le
    rw [w552198]
    linarith
  have w179759 : |s 0 - s 1| * |P| ≤ 2 * G + |t 0 - t 1| * |Q| := by
    have h1 : (s 0 - s 1) * P =
        (w502595 k a w718370 w097933 c p d (s 0) (t 0) - w502595 k a w718370 w097933 c p d (s 1) (t 1)) -
        (t 0 - t 1) * Q := by rw [w759487]; ring
    rw [← abs_mul, h1]
    have h2 := hsub (w502595 k a w718370 w097933 c p d (s 0) (t 0) - w502595 k a w718370 w097933 c p d (s 1) (t 1))
      ((t 0 - t 1) * Q)
    have h3 := hsub (w502595 k a w718370 w097933 c p d (s 0) (t 0)) (w502595 k a w718370 w097933 c p d (s 1) (t 1))
    rw [abs_mul] at h2
    linarith
  have w671499 : |s 0 - s 1| * (L * σ * Y ^ (k + 1)) ≤
      2 * G * Y + w783627 * |t 0 - t 1| * (σ ^ 2 * Y ^ k) := by
    have h1 : |s 0 - s 1| * (L * σ * Y ^ k) ≤ |s 0 - s 1| * |P| :=
      mul_le_mul_of_nonneg_left hPb (abs_nonneg _)
    have h2 : |t 0 - t 1| * (Y * |Q|) ≤ |t 0 - t 1| * (w783627 * (σ ^ 2 * Y ^ k)) :=
      mul_le_mul_of_nonneg_left hQb (abs_nonneg _)
    have h3 : |s 0 - s 1| * (L * σ * Y ^ (k + 1)) = Y * (|s 0 - s 1| * (L * σ * Y ^ k)) := by ring
    have h4 := mul_le_mul_of_nonneg_left (le_trans h1 w179759) w597482.le
    rw [h3]
    linarith
  have hW : |s 0 - s 1| ≤ C * (G / (σ * Y ^ k) + |t 0 - t 1| * σ / Y) := by
    have hpos : 0 < L * σ * Y ^ (k + 1) := by positivity
    refine le_of_mul_le_mul_right ?_ hpos
    have e1 : C * (G / (σ * Y ^ k) + |t 0 - t 1| * σ / Y) * (L * σ * Y ^ (k + 1)) =
        (C * L) * (G * Y + |t 0 - t 1| * (σ ^ 2 * Y ^ k)) := by
      have w203449 := w732630.ne'
      have w515559 := w597482.ne'
      field_simp
      ring
    rw [e1]
    have h1 : 0 ≤ G * Y := by positivity
    have h2 : 0 ≤ |t 0 - t 1| * (σ ^ 2 * Y ^ k) := by positivity
    have h3 : 2 * (G * Y) ≤ (C * L) * (G * Y) := mul_le_mul_of_nonneg_right (by linarith) h1
    have h4 : w783627 * (|t 0 - t 1| * (σ ^ 2 * Y ^ k)) ≤ (C * L) * (|t 0 - t 1| * (σ ^ 2 * Y ^ k)) :=
      mul_le_mul_of_nonneg_right (by linarith) h2
    linarith
  refine le_trans hW (mul_le_mul_of_nonneg_left ?_ (by linarith))
  gcongr

end w780297

end w439130.v648205.w626428
