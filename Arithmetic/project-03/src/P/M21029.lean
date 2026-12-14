module
public import P.M43861
public import P.M96122

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

theorem w671007 {A : ℕ → ℕ → ℕ → ℕ} (hN : w518217 A) (hU : w122777)
    (h1 : w902394) (hB : w895455) (w368621 : w672945) : w576968 (w506506 A) := by
  intro n d K _ _ hd T a x hx hsum w867565
  obtain ⟨w671926, hAD⟩ := hB.1 K n a
  obtain ⟨_, _, w595136, _⟩ := w368621 K n 0 (fun _ => 0) T
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by simp only [w802410] at hAD; linarith
  have w110546 : (1 : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hcast : (w506506 A n d : ℝ) =
      (A n d 0 : ℝ) + ((n.choose 2 : ℝ) + 1) * (2 * n + 1) + n + 1 := by
    simp only [w506506]; push_cast; ring
  rw [hcast]
  have w702718 : (0 : ℝ) ≤ A n d 0 := Nat.cast_nonneg _
  have w055743 : (0 : ℝ) ≤ n.choose 2 := Nat.cast_nonneg _
  have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  match n, a, x, hx, hsum, w867565, w671926, hAD, hcast, w702718, w055743, w143865 with
  | 0, a, x, _, hsum, _, _, _, _, _, _, _ => simp at hsum
  | 1, a, x, _, hsum, _, w671926, _, _, w702718, w055743, w143865 =>
    have w313712 := h1 K a x (by simpa using hsum)
    have hpos : 0 ≤ w819823 a + Real.log |(discr K : ℝ)| + Real.log (w285502 T) := by positivity
    have w639332 : (1 : ℝ) ≤ (A 1 d 0 : ℝ) + ((Nat.choose 1 2 : ℕ) + 1) * (2 * ((1 : ℕ) : ℝ) + 1) + ((1 : ℕ) : ℝ) + 1 := by
      push_cast; nlinarith
    have := mul_le_mul_of_nonneg_right w639332 (by positivity : (0 : ℝ) ≤ 1 + w819823 a + Real.log |(discr K : ℝ)| + Real.log (w285502 T))
    nlinarith
  | m + 2, a, x, hx, hsum, w867565, w671926, _, _, w702718, w055743, w143865 =>
    obtain ⟨w309844, hN1, w984379⟩ := hU K (m + 2) T a x hx hsum w867565
    have hs : ∑ i, w650675 a x i = 0 := by
      rw [Fin.sum_univ_succ]; simp only [w650675, Fin.cons_zero, Fin.cons_succ]; rw [hsum]; ring
    have key := hN (m + 2) d 0 (by omega) K hd (w650675 a x) hs w309844
    simp only [Nat.cast_zero, zero_add, div_one] at key
    have w061437 : Real.log (w285502 T) / (Module.finrank ℚ K : ℝ) ≤ Real.log (w285502 T) := div_le_self w595136 w110546
    have hc0 : (0 : ℝ) ≤ (((m + 2).choose 2 : ℕ) : ℝ) + 1 := by positivity
    have w646646 : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 : w655385 (w650675 a x) ≤ Real.log (w285502 T) + 2 * ((m + 2 : ℕ) : ℝ) * w819823 a := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hc0
    have w619914 : Real.log (w285502 T) + 2 * ((m + 2 : ℕ) : ℝ) * w819823 a ≤ (2 * ((m + 2 : ℕ) : ℝ) + 1) *
        (1 + w819823 a + Real.log |(discr K : ℝ)| + Real.log (w285502 T)) := by
      nlinarith [mul_nonneg w646646 hD0, mul_nonneg w646646 w595136]
    have w674330 := mul_le_mul_of_nonneg_left w619914 hc0
    have w399631 : (A (m + 2) d 0 : ℝ) * (1 + Real.log |(discr K : ℝ)|) ≤
        (A (m + 2) d 0 : ℝ) * (1 + w819823 a + Real.log |(discr K : ℝ)| + Real.log (w285502 T)) :=
      mul_le_mul_of_nonneg_left (by linarith) w702718
    have w514551 : ((m + 2 : ℕ) : ℝ) * w819823 a ≤
        ((m + 2 : ℕ) : ℝ) * (1 + w819823 a + Real.log |(discr K : ℝ)| + Real.log (w285502 T)) :=
      mul_le_mul_of_nonneg_left (by linarith) w646646
    have hS0 : 0 ≤ 1 + w819823 a + Real.log |(discr K : ℝ)| + Real.log (w285502 T) := by linarith
    linarith

theorem w555405 {A : ℕ → ℕ → ℕ → ℕ} (hN : w518217 A) (w512847 : w430728)
    (h2 : w418874) : w780637 (w616419 A) := by
  intro n a hsum hgcd w867565 i
  have w905096 : ∀ m : ℕ, (1 : ℝ) ≤ 2 * (w182909 m : ℝ) → (1 : ℝ) ≤ (2 * (w182909 m : ℝ)) ^ w616419 A n :=
    fun m h => one_le_pow₀ h
  match n, a, hsum, hgcd, w867565, i with
  | 0, a, hsum, hgcd, _, _ =>
    exfalso
    have h0 : a 0 = 0 := by simpa using hsum
    have : Finset.univ.gcd a = 0 := Finset.gcd_eq_zero_iff.mpr (by intro j _; fin_cases j; exact h0)
    rw [this] at hgcd; exact zero_ne_one hgcd
  | 1, a, hsum, hgcd, w867565, i =>
    have w713276 : ∀ j, a j ≠ 0 := by
      intro j hj
      have := w867565 {j} (Finset.singleton_nonempty j) (by
        intro h; have := congrArg Finset.card h; simp at this)
      simp [hj] at this
    obtain ⟨_, hR, _⟩ := w512847 1 a hgcd w713276
    have w254759 : a 0 + a 1 = 0 := by simpa [Fin.sum_univ_two] using hsum
    have hi := h2.1 a w254759 hgcd i
    have : |(a i : ℝ)| = 1 := by exact_mod_cast hi
    rw [this]
    exact w905096 _ (by linarith)
  | m + 2, a, hsum, hgcd, w867565, i =>
    have w713276 : ∀ j, a j ≠ 0 := by
      intro j hj
      have := w867565 {j} (Finset.singleton_nonempty j) (by
        intro h; have := congrArg Finset.card h; simp at this)
      simp [hj] at this
    obtain ⟨hH, hU, hR, hle⟩ := w512847 (m + 2) a hgcd w713276
    have w707410 : ∑ j, (a j : ℚ) = 0 := by exact_mod_cast hsum
    have w888622 : w820413 (fun j => (a j : ℚ)) := by
      intro I hI w593586 h
      apply w867565 I hI w593586
      simp only at h
      exact_mod_cast h
    have key := hN (m + 2) 1 0 (by omega) ℚ (Module.finrank_self ℚ) (fun j => (a j : ℚ)) w707410 w888622
    rw [hH, h2.2] at key
    push_cast at key
    have hai : (1 : ℝ) ≤ |(a i : ℝ)| := by exact_mod_cast Int.one_le_abs (w713276 i)
    have w203211 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have w219289 : (0 : ℝ) < w182909 (∏ j, (a j).natAbs) := by linarith
    have w673743 : 0 ≤ Real.log (w182909 (∏ j, (a j).natAbs) : ℝ) := Real.log_nonneg hR
    rw [← Real.log_le_log_iff (by linarith) (by positivity), Real.log_pow,
      Real.log_mul (by norm_num) (by linarith)]
    have w150877 : Real.log |(a i : ℝ)| ≤ Real.log (w646365 a) := Real.log_le_log (by linarith) (hle i)
    have w671926 : (0 : ℝ) ≤ A (m + 2) 1 0 := Nat.cast_nonneg _
    have hcast : ((w616419 A (m + 2) : ℕ) : ℝ) =
        2 * (A (m + 2) 1 0 : ℝ) + (((m + 2).choose 2 : ℕ) : ℝ) + 1 := by
      simp only [w616419]; push_cast; ring
    rw [hcast]
    have w055743 : (0 : ℝ) ≤ (((m + 2).choose 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    push_cast at w055743 ⊢
    have hU' := mul_le_mul_of_nonneg_left hU (by positivity : (0 : ℝ) ≤ ((m + 2 : ℕ).choose 2 : ℝ) + 1)
    push_cast at hU'
    nlinarith [mul_nonneg w671926 w673743, mul_nonneg w055743 w673743, mul_le_mul_of_nonneg_left w203211 w671926]

end w439130.v447140.v804606
