module

public import P.M77324

@[expose] public section

noncomputable section

namespace w387988.w703637

open Polynomial Finset

private lemma w533032 (d H b : ℕ) : 18 * (d + 1) * (b + 1) ≤ w429284 d H b :=
  Nat.le_add_left _ _

private lemma w594149 (d H b : ℕ) :
    w214784 d H + d ≤ w429284 d H b := by
  unfold w429284
  have : d ≤ 18 * (d + 1) * (b + 1) := by nlinarith
  omega

private lemma w021400 (K : ℕ → ℕ → ℕ → ℕ) {d H k a b N L : ℕ}
    (hN : w537312 K d H k a b ≤ N) (w188591 : N ≤ L ^ (a + 1)) :
    3 * (b + 1) * 4 ^ (k * w429284 d H b) ≤ L := by
  have h : (3 * (b + 1) * 4 ^ (k * w429284 d H b)) ^ (a + 1) ≤ L ^ (a + 1) :=
    le_trans (le_trans (Nat.le_add_left _ _) hN) w188591
  exact (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero a)).1 h

open scoped Classical in
theorem w187577 : w161925 := by
  intro w254330 w745520 w641307 K hK f hf H hH k hk a b N L hN w188591 w854536
  have w808970 := w594149 f.natDegree H b
  have w937906 := w533032 f.natDegree H b
  have hper := w021400 K hN w188591
  obtain ⟨w035439, w558496⟩ := w254330 f hf H hH k hk (w429284 f.natDegree H b) w808970
  have w762939 := w641307 K hK f hf H hH a b N L (le_trans (Nat.le_add_right _ _) hN) w188591 w854536
  have hE := abs_le.1 (w745520 f k (w429284 f.natDegree H b) N L)
  set z := w429284 f.natDegree H b with hz
  set d := f.natDegree with hd
  set P : ℝ := ∏ p ∈ (range (z + 1)).filter Nat.Prime,
    (1 - (w073897 f (p ^ k) : ℝ) / (p : ℝ) ^ k) with hP
  set c := w378734 f k with hc
  have w467323 : (w240557 f k N L : ℝ) ≤
      (#{m ∈ Ioc (N : ℤ) (N + L) | ∀ p ∈ (range (z + 1)).filter Nat.Prime,
        ¬ (p : ℤ) ^ k ∣ f.eval m} : ℝ) := by
    unfold w240557
    refine Nat.cast_le.2 (card_le_card fun m hm => ?_)
    simp only [mem_filter] at hm ⊢
    exact ⟨hm.1, fun p hp => hm.2.2 p hp.2⟩
  have w091380 : (#{m ∈ Ioc (N : ℤ) (N + L) | ∀ p ∈ (range (z + 1)).filter Nat.Prime,
        ¬ (p : ℤ) ^ k ∣ f.eval m} : ℝ) ≤ (w240557 f k N L : ℝ) +
      (#{m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ f.eval m} : ℝ) := by
    suffices key : #{m ∈ Ioc (N : ℤ) (N + L) | ∀ p ∈ (range (z + 1)).filter Nat.Prime,
        ¬ (p : ℤ) ^ k ∣ f.eval m} ≤ #{m ∈ Ioc (N : ℤ) (N + L) | w074685 k (f.eval m)} +
        #{m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ f.eval m} by
      unfold w240557
      exact_mod_cast key
    refine le_trans (card_le_card fun m hm => ?_) (card_union_le _ _)
    simp only [mem_filter, mem_union] at hm ⊢
    obtain ⟨w438260, w763151⟩ := hm
    by_cases hpf : w074685 k (f.eval m)
    · exact Or.inl ⟨w438260, hpf⟩
    · refine Or.inr ⟨w438260, ?_⟩
      by_cases h0 : f.eval m = 0
      · obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (z + 1)
        exact ⟨p, hpp, hp, by rw [h0]; exact dvd_zero _⟩
      · have : ∃ p : ℕ, p.Prime ∧ (p : ℤ) ^ k ∣ f.eval m := by
          by_contra w713276
          push Not at w713276
          exact hpf ⟨h0, w713276⟩
        obtain ⟨p, hp, w672845⟩ := this
        refine ⟨p, hp, ?_, dvd_trans (pow_dvd_pow _ hk) w672845⟩
        by_contra hpz
        push Not at hpz
        exact w763151 p ⟨mem_range.2 (Nat.lt_succ_of_le hpz), hp⟩ w672845
  have hb : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have w262360 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have w239236 : 3 * ((b : ℝ) + 1) * 4 ^ (k * z) ≤ L := by exact_mod_cast hper
  have h4 : (4 : ℝ) ^ (k * z) ≤ (L : ℝ) / (3 * ((b : ℝ) + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have w296663 : 18 * ((d : ℝ) + 1) * ((b : ℝ) + 1) ≤ z := by exact_mod_cast w937906
  have hzpos : (0 : ℝ) < z := lt_of_lt_of_le (by positivity) w296663
  have w441784 : (d : ℝ) / z * L ≤ (L : ℝ) / (18 * ((b : ℝ) + 1)) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hzpos (by positivity)]
    have : 18 * (d : ℝ) * ((b : ℝ) + 1) ≤ z := by nlinarith
    nlinarith
  have w758452 : (P - c) * L ≤ (d : ℝ) / z * L := mul_le_mul_of_nonneg_right w558496 w262360
  have w441946 : 0 ≤ (P - c) * L := mul_nonneg w035439 w262360
  have w694113 : (L : ℝ) / (3 * ((b : ℝ) + 1)) = (L : ℝ) / ((b : ℝ) + 1) / 3 := by
    rw [div_div, mul_comm (3 : ℝ)]
  have w430575 : (L : ℝ) / (18 * ((b : ℝ) + 1)) = (L : ℝ) / ((b : ℝ) + 1) / 18 := by
    rw [div_div, mul_comm (18 : ℝ)]
  have hLP : (L : ℝ) * P = c * L + (P - c) * L := by ring
  rw [w694113] at h4 w762939
  rw [w430575] at w441784
  rw [abs_le]
  constructor <;> linarith

end w387988.w703637
