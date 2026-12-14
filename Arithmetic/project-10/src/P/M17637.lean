module

public import P.M38247

@[expose] public section

namespace w387988.w007212

open w387988.w304991

private theorem w811832 (A B : ℤ) : 0 < w825106 A B :=
  Finset.prod_pos fun p hp => by
    have hp0 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).pos
    split_ifs <;> positivity

private theorem w047125 (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ) :
    0 < w481203 f A B := by
  have := w811832 A B
  unfold w481203
  positivity

private theorem w357248 {d N X : ℝ} (hd : 0 < d) (hN : 0 < N) :
    d ≤ d / N * X ↔ N ≤ X := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hN, mul_le_mul_iff_right₀ hd]

private theorem w975899 (hB : w612830) (f : ℕ → ℤ → ℤ → ℕ) (X : ℝ) (n : ℕ)
    (A B : ℤ) : |w838486 f X n A B| ≤ 1 := by
  have hs : |(w824164 n A B : ℝ)| ≤ 1 := by exact_mod_cast (hB f n A B).1
  have hi : |w869347 (((|w160820 A B| : ℤ) : ℝ) ≤ w828620 f n A B * X)| ≤ 1 := by
    unfold w869347; split_ifs <;> simp
  rw [w838486, abs_mul]
  simpa using mul_le_mul hs hi (abs_nonneg _) zero_le_one

theorem w828700 : w451728 := by
  intro hId w862596 w259668 f X Y hY A B hD
  set M := 36 * (w160820 A B).natAbs ^ 3
  set T := M.divisors.filter fun n => ¬ n ≤ ⌊Y⌋₊
  have hM : M ≠ 0 := by simp [M, hD]
  have hd : (0 : ℝ) < ((|w160820 A B| : ℤ) : ℝ) := by exact_mod_cast abs_pos.2 hD
  have hN : (0 : ℝ) < w481203 f A B := by exact_mod_cast w047125 f A B
  have w491845 : ∑ n ∈ M.divisors, w838486 f X n A B =
      w869347 (w102580 A B ∧ (w481203 f A B : ℝ) ≤ X) := by
    refine (hId f A B hD fun v => w869347 (((|w160820 A B| : ℤ) : ℝ) ≤ v * X)).trans ?_
    rw [w357248 hd hN]
    by_cases hR : w102580 A B <;> by_cases hX : (w481203 f A B : ℝ) ≤ X <;>
      simp [w869347, hR, hX]
  have w886106 : ∑ n ∈ M.divisors.filter (· ≤ ⌊Y⌋₊), w838486 f X n A B =
      ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, w838486 f X n A B := by
    refine Finset.sum_subset (fun n hn => ?_) fun n hn hn' => ?_
    · obtain ⟨hn, w981415⟩ := Finset.mem_filter.1 hn
      exact Finset.mem_Icc.2 ⟨Nat.pos_of_mem_divisors hn, w981415⟩
    · obtain ⟨hn1, w981415⟩ := Finset.mem_Icc.1 hn
      have hs : w824164 n A B = 0 := by
        by_contra hs
        exact hn' (Finset.mem_filter.2
          ⟨Nat.mem_divisors.2 ⟨(w862596 A B hD).1 n hn1 hs, hM⟩, w981415⟩)
      simp [w838486, hs]
  rw [← w491845, ← w886106, ← Finset.sum_filter_add_sum_filter_not M.divisors (· ≤ ⌊Y⌋₊),
    add_sub_cancel_left]
  by_cases htail : w841056 f X Y A B
  ·
    have h1 : w869347 (w841056 f X Y A B) = 1 := by simp [w869347, htail]
    rw [h1, one_mul,
      ← Finset.sum_filter_of_ne (p := fun n => w824164 n A B ≠ 0) fun n _ h hs => h (by
        simp [w838486, hs])]
    refine (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun n _ => w975899 w259668 f X n A B).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (T.filter fun n => w824164 n A B ≠ 0).card ≤
        (M.divisors.filter fun n => w824164 n A B ≠ 0).card :=
      Finset.card_le_card fun n hn => by
        simp only [T, Finset.mem_filter] at hn ⊢
        exact ⟨hn.1.1, hn.2⟩
    exact_mod_cast hcard.trans (w862596 A B hD).2
  ·
    rw [Finset.sum_eq_zero fun n hn => ?_]
    · simp [w869347, htail]
    obtain ⟨-, w981415⟩ := Finset.mem_filter.1 hn
    have w515559 : Y < n := (Nat.floor_lt (by linarith)).1 (not_le.1 w981415)
    by_cases hs : w824164 n A B = 0
    · simp [w838486, hs]
    · have hle : ¬ ((|w160820 A B| : ℤ) : ℝ) ≤ w828620 f n A B * X := fun h =>
        htail ⟨hD, n, w515559, hs, h⟩
      simp only [w838486, w869347, hle, ↓reduceIte, mul_zero]

end w387988.w007212
