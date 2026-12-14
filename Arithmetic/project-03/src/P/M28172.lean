module
public import P.M75280
public import P.M67970

@[expose] public section

namespace w439130.v447140.v804606
open NumberField Polynomial

private theorem w807252 {a b : ℕ} (h : a ≤ b) : w026530 a ≤ w026530 b := by
  unfold w026530
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · obtain rfl : a = 0 := by omega
    exact le_rfl
  · calc (2 * a) ^ (a + 1) ≤ (2 * b) ^ (a + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2 * b) ^ (b + 1) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem w633393 (f : ℕ → ℕ → ℕ) {n d N D : ℕ} (hn : n ≤ N) (hd : d ≤ D) :
    f n d ≤ ∑ n ∈ Finset.range (N + 1), ∑ d ∈ Finset.range (D + 1), f n d :=
  (Finset.single_le_sum (f := fun d => f n d) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 (by omega))).trans
    (Finset.single_le_sum (f := fun n => ∑ d ∈ Finset.range (D + 1), f n d) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega)))

theorem w366719 : w852687 := by
  intro A C hInt hH w027095 hA hC K _ _ N M n α P hd hn hinj w713276 hα hgen w795580 w734129 r m hr hm hz m'
  have hL : 0 < w558593 N := Nat.factorial_pos _
  obtain ⟨Lt, w829372, w788170, w225853⟩ := w821790 K
  have w157548 : Lt ∣ w558593 N := Nat.dvd_factorial w829372 (w788170.trans (w807252 hd))
  have w473603 : ∀ ζ : K, (∃ m : ℕ, 0 < m ∧ ζ ^ m = 1) → ζ ^ w558593 N = 1 := by
    intro ζ h
    obtain ⟨q, hq⟩ := w157548
    rw [hq, pow_mul, w225853 ζ h, one_pow]
  obtain ⟨n', β, Q, hn', hβ, w307765, w308868, w480332, hQb, heq⟩ :=
    w027095 K N M (w558593 N) (w620534 N M) n α P hn hinj w713276 hα w795580 w734129 hL w473603 r hr
  rw [heq] at hz ⊢
  rcases Nat.eq_zero_or_pos n' with rfl | hpos
  · simp [w321188]
  exfalso
  have hN : 0 < N := by omega
  have hR1 : 1 ≤ w014511 N M := by
    unfold w014511 w103718 w620534
    have := Nat.factorial_pos N
    exact Nat.succ_le_of_lt (by positivity)
  have w820559 : (1 : ℝ) ≤ w014511 N M := by exact_mod_cast hR1
  have w944736 : (w822122 A C N M : ℝ) < m := by exact_mod_cast hm
  unfold w822122 at w944736
  push_cast at w944736
  by_cases w264725 : ∀ s, (Q s).eval (((m : ℤ)) : K) = 0
  · have := hInt K (w014511 N M) (Q ⟨0, hpos⟩) (w307765 _) w820559 (hQb _) m (w264725 _)
    simp only [Int.cast_natCast, Nat.abs_cast] at this
    have h0 : (0 : ℝ) ≤ (w650601 A N : ℝ) * (1 + w558593 N * (M + 1) + N * w014511 N M +
      w939136 C N * (M + 2)) := by positivity
    linarith
  · push Not at w264725
    have hb := hA n' N _ K rfl β Q hβ (fun i => (w308868 i).le) m
      (by simpa [w321188] using hz) w264725
    have w463900 : ∀ x : ℝ, 0 < x → Real.log x ≤ x := fun x hx => (Real.log_le_sub_one_of_pos hx).trans (by linarith)
    have h1 : w819823 β ≤ w558593 N * (M + 1 : ℝ) := by
      refine (hH K n' _ β (by exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos M)) w480332).trans ?_
      push_cast
      rw [Real.log_pow]
      exact mul_le_mul_of_nonneg_left (w463900 _ (by positivity)) (by positivity)
    have h2 : ∑ i, w819823 (fun j : Fin (N + 1) => (Q i).coeff j) ≤ N * (w014511 N M : ℝ) := by
      calc _ ≤ ∑ _i : Fin n', (w014511 N M : ℝ) := Finset.sum_le_sum fun i _ =>
            (hH K _ _ _ w820559 fun j => hQb i j).trans (w463900 _ (by linarith))
        _ = n' * (w014511 N M : ℝ) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hn'.trans hn) (by linarith)
    have h3 : Real.log |(discr K : ℝ)| ≤ w939136 C N * (M + 2 : ℝ) := by
      have hα' : w819823 α ≤ M + 1 :=
        (hH K n ((M : ℝ) + 1) α (le_add_of_nonneg_left (Nat.cast_nonneg M)) hα).trans (w463900 _ (by positivity))
      refine (hC n _ K rfl α hgen).trans ?_
      have hc : (C n (Module.finrank ℚ K) : ℝ) ≤ w939136 C N := by
        exact_mod_cast w633393 C hn hd
      calc _ ≤ (C n (Module.finrank ℚ K) : ℝ) * (M + 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
    have ha : (A n' N (Module.finrank ℚ K) : ℝ) ≤ w650601 A N := by
      exact_mod_cast w633393 (fun n d => A n N d) (hn'.trans hn) hd
    have h4 : (A n' N (Module.finrank ℚ K) : ℝ) * (1 + w561748 N β Q + Real.log |(discr K : ℝ)|) ≤
        (w650601 A N : ℝ) * (1 + w558593 N * (M + 1) + N * w014511 N M +
      w939136 C N * (M + 2)) :=
      (mul_le_mul_of_nonneg_left (by unfold w561748; linarith) (by positivity)).trans
        (mul_le_mul_of_nonneg_right ha (by positivity))
    simp only [Int.cast_natCast, Nat.abs_cast] at hb
    linarith

end w439130.v447140.v804606
