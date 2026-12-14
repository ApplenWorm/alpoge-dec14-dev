module

public import P.M45620

@[expose] public section

namespace w387988.w593100

open Finset Real

private noncomputable def w701421 (a : ℤ) : ℝ := (max 1 ((a : ℝ) ^ 2))⁻¹

private lemma w575724 (a : ℤ) : 0 ≤ w701421 a := by
  unfold w701421
  positivity

private lemma w844100 {a : ℤ} (ha : a ≠ 0) : w701421 a = 1 / (a : ℝ) ^ 2 := by
  have : (1 : ℝ) ≤ (a : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact one_le_pow₀ (by exact_mod_cast Int.one_le_abs ha)
  rw [w701421, max_eq_right this, one_div]

private lemma w579093 : HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
  simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two

private lemma w950394 : HasSum w701421 (1 + π ^ 2 / 6 + π ^ 2 / 6) := by
  refine HasSum.of_nat_of_neg_add_one ((hasSum_nat_add_iff' 1).mp ?_) ?_
  · convert w579093 using 1
    · ext n
      rw [w844100 (by omega)]
      push_cast
      ring
    · simp [w701421]
  · convert w579093 using 1
    ext n
    rw [w844100 (by omega)]
    push_cast
    ring

private lemma w670308 (n : Fin 2 → ℤ) {k : ℕ} (hk : 4 ≤ k) :
    (‖n‖ ^ k)⁻¹ ≤ w701421 (n 0) * w701421 (n 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa [zero_pow (by omega : k ≠ 0)] using
      mul_nonneg (w575724 0) (w575724 0)
  have hle (i : Fin 2) : |(n i : ℝ)| ≤ ‖n‖ := by
    simpa [Int.norm_eq_abs] using norm_le_pi_norm n i
  have w313712 : 1 ≤ ‖n‖ := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    exact (show (1 : ℝ) ≤ |(n i : ℝ)| by exact_mod_cast Int.one_le_abs hi).trans (hle i)
  have hsq (i : Fin 2) : max 1 ((n i : ℝ) ^ 2) ≤ ‖n‖ ^ 2 := by
    refine max_le (one_le_pow₀ w313712) ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hle i) 2
  have w728137 : max 1 ((n 0 : ℝ) ^ 2) * max 1 ((n 1 : ℝ) ^ 2) ≤ ‖n‖ ^ k :=
    calc _ ≤ ‖n‖ ^ 2 * ‖n‖ ^ 2 := mul_le_mul (hsq 0) (hsq 1) (by positivity) (by positivity)
      _ = ‖n‖ ^ 4 := by ring
      _ ≤ ‖n‖ ^ k := pow_le_pow_right₀ w313712 hk
  rw [w701421, w701421, ← mul_inv]
  exact inv_anti₀ (by positivity) w728137

private lemma w409859 (s : Finset ℤ) : ∑ a ∈ s, w701421 a ≤ 5 := by
  refine (sum_le_hasSum s (fun a _ ↦ w575724 a) w950394).trans ?_
  nlinarith [pi_lt_d2, pi_pos]

theorem w134423 : w204826 := by
  intro k hk
  refine Real.tsum_le_of_sum_le (fun n ↦ by positivity) fun s ↦ ?_
  let pair : (Fin 2 → ℤ) → ℤ × ℤ := fun n ↦ (n 0, n 1)
  have hinj : Set.InjOn pair s := fun a _ b _ h ↦ by
    simp only [pair, Prod.mk.injEq] at h
    funext i
    fin_cases i
    exacts [h.1, h.2]
  have hsub : s.image pair ⊆ s.image (· 0) ×ˢ s.image (· 1) := by
    intro p hp
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_image_of_mem _ hn, mem_image_of_mem _ hn⟩
  calc ∑ n ∈ s, (‖n‖ ^ k)⁻¹ ≤ ∑ n ∈ s, w701421 (n 0) * w701421 (n 1) :=
        sum_le_sum fun n _ ↦ w670308 n hk
    _ = ∑ p ∈ s.image pair, w701421 p.1 * w701421 p.2 := 
        (sum_image (f := fun p : ℤ × ℤ ↦ w701421 p.1 * w701421 p.2) hinj).symm
    _ ≤ ∑ p ∈ s.image (· 0) ×ˢ s.image (· 1), w701421 p.1 * w701421 p.2 :=
        sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦
          mul_nonneg (w575724 _) (w575724 _)
    _ = (∑ a ∈ s.image (· 0), w701421 a) * ∑ b ∈ s.image (· 1), w701421 b := by
        rw [sum_product, sum_mul_sum]
    _ ≤ 5 * 5 := mul_le_mul (w409859 _) (w409859 _)
        (sum_nonneg fun a _ ↦ w575724 a) (by norm_num)
    _ = 25 := by norm_num

end w387988.w593100
