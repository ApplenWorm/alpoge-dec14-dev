module
public import P.M29757
public import Mathlib.NumberTheory.Multiplicity

@[expose] public section

namespace w387988

theorem w033175 : w757707 := by
  intro a n p ha hp hdvd hsq
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hsq
  have hb : 1 ≤ a ^ n := Nat.one_le_pow _ _ (by omega)
  obtain ⟨t, ht⟩ := hdvd
  have w167635 : ¬ p ∣ t := by
    rintro ⟨s, rfl⟩
    exact hsq ⟨s, by rw [ht]; ring⟩
  have hbt : (a : ℤ) ^ n = 1 + p * t := by
    have h := congrArg (fun m : ℕ => (m : ℤ)) ht
    push_cast [Nat.cast_sub hb] at h
    linarith
  refine ⟨fun hpa => ?_, fun w245098 => ?_⟩
  · have h1 : (p : ℤ) ∣ (a : ℤ) ^ n := by exact_mod_cast dvd_pow hpa hn
    have h2 : (p : ℤ) ∣ 1 := by
      have : (1 : ℤ) = a ^ n - p * t := by linarith
      rw [this]
      exact dvd_sub h1 (dvd_mul_right _ _)
    exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h2)
  · have hw : (p : ℤ) ^ 2 ∣ (a : ℤ) ^ (p - 1) - 1 := by
      obtain ⟨q, hq⟩ : ∃ q, a ^ (p - 1) = p ^ 2 * q + 1 := by
        have h := Nat.div_add_mod (a ^ (p - 1)) (p ^ 2)
        rw [w245098] at h
        exact ⟨_, h.symm⟩
      refine ⟨q, ?_⟩
      have h := congrArg (fun m : ℕ => (m : ℤ)) hq
      push_cast at h
      linarith
    have w462571 : (p : ℤ) ^ 2 ∣ (1 + p * t) ^ (p - 1) - 1 := by
      rw [← hbt, ← pow_mul, mul_comm, pow_mul]
      simpa using hw.trans (sub_dvd_pow_sub_pow ((a : ℤ) ^ (p - 1)) 1 n)
    have w427748 := sq_dvd_add_pow_sub_sub ((p : ℤ) * t) 1 (p - 1)
    simp only [one_pow, one_mul] at w427748
    have w745081 : (p : ℤ) * p ∣ p * (t * (p - 1 : ℕ)) := by
      have h := dvd_sub w462571 ((pow_dvd_pow_of_dvd (dvd_mul_right (p : ℤ) t) 2).trans w427748)
      rw [← sq]
      convert h using 1
      ring
    have w157548 : p ∣ t * (p - 1) := by
      exact_mod_cast (mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero)).mp w745081
    rcases hp.dvd_mul.mp w157548 with h | h
    · exact w167635 h
    · have := hp.two_le
      have := Nat.le_of_dvd (by omega) h
      omega

end w387988
