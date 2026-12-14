module
public import P.M29757

@[expose] public section

namespace w387988

open w351061

private theorem w147360 {n m : ℕ} (h : n.factorial + 1 = m ^ 2) :
    ∃ k : ℕ, 0 < k ∧ m = 2 * k + 1 ∧ n.factorial = 4 * (k * (k + 1)) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
  · have h' : n.factorial + 1 = 4 * k ^ 2 := by rw [h]; ring
    rcases le_or_gt n 1 with hn | hn
    · have := Nat.factorial_eq_one.2 hn
      omega
    · have := Nat.dvd_factorial two_pos hn
      omega
  · refine ⟨k, Nat.pos_of_ne_zero fun hk => Nat.factorial_ne_zero n ?_, rfl, by nlinarith [h]⟩
    subst hk
    simpa using h

theorem w802691 : w683600 := by
  rintro ⟨-, -, -, hdvd⟩ hprim ε K hε habc n m h
  obtain ⟨k, hk, rfl, hfac⟩ := w147360 h
  have w062432 : w856042 (k * 1 * (k + 1)) ≤ 4 ^ n := by
    exact (hdvd _ _ ⟨4, by rw [hfac]; ring⟩ (Nat.factorial_ne_zero n)).trans
      (hprim _ _ (Nat.factorial_ne_zero n) fun p hp hpn => hp.dvd_factorial.1 hpn)
  have hab := habc k 1 (k + 1) hk one_pos (Nat.coprime_one_right k) rfl
  have w462571 : (w856042 (k * 1 * (k + 1)) : ℝ) ^ (1 + ε) ≤ (4 : ℝ) ^ ((n : ℝ) * (1 + ε)) := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (mod_cast w062432) (by linarith)
  have hK : 0 ≤ K := by
    by_contra hK
    have := mul_nonpos_of_nonpos_of_nonneg (not_le.1 hK).le
      (Real.rpow_nonneg (Nat.cast_nonneg (w856042 (k * 1 * (k + 1)))) (1 + ε))
    push_cast at hab
    linarith
  push_cast at hab ⊢
  nlinarith [mul_le_mul_of_nonneg_left w462571 hK]

end w387988
