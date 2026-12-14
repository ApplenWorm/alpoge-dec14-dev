module
public import P.M83014

namespace w387988

private lemma w419236 {A B A' B' : ℤ} {p : ℕ} (hp : p.Prime)
    (hA : A = (p : ℤ) ^ 4 * A') (hB : B = (p : ℤ) ^ 6 * B') (h : A ≠ 0 ∨ B ≠ 0) :
    A'.natAbs + B'.natAbs < A.natAbs + B.natAbs := by
  have h2 := hp.two_le
  have h4 : 2 ≤ p ^ 4 := le_trans h2 (Nat.le_self_pow (by norm_num) p)
  have w911673 : 2 ≤ p ^ 6 := le_trans h2 (Nat.le_self_pow (by norm_num) p)
  have eA : A.natAbs = p ^ 4 * A'.natAbs := by
    rw [hA, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  have eB : B.natAbs = p ^ 6 * B'.natAbs := by
    rw [hB, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  have hpos : 0 < A'.natAbs + B'.natAbs := by
    rcases h with h | h
    · have : A' ≠ 0 := by rintro rfl; exact h (by rw [hA, mul_zero])
      have := Int.natAbs_pos.2 this
      omega
    · have : B' ≠ 0 := by rintro rfl; exact h (by rw [hB, mul_zero])
      have := Int.natAbs_pos.2 this
      omega
  have ha := Nat.mul_le_mul_right A'.natAbs h4
  have hb := Nat.mul_le_mul_right B'.natAbs w911673
  rw [eA, eB]
  linarith

private lemma w290382 (n : ℕ) : ∀ A B : ℤ,
    A.natAbs + B.natAbs = n → (A ≠ 0 ∨ B ≠ 0) →
      ∃ A' B' u : ℤ, u ≠ 0 ∧ w102580 A' B' ∧ A = u ^ 4 * A' ∧ B = u ^ 6 * B' := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A B hn h0
  by_cases w418967 : w102580 A B
  · exact ⟨A, B, 1, one_ne_zero, w418967, by ring, by ring⟩
  · unfold w102580 at w418967
    push Not at w418967
    obtain ⟨p, hp, ⟨A₁, hA₁⟩, ⟨B₁, hB₁⟩⟩ := w418967
    have h1 : A₁ ≠ 0 ∨ B₁ ≠ 0 := by
      rcases h0 with h | h
      · exact Or.inl (by rintro rfl; exact h (by rw [hA₁, mul_zero]))
      · exact Or.inr (by rintro rfl; exact h (by rw [hB₁, mul_zero]))
    have hlt := w419236 hp hA₁ hB₁ h0
    obtain ⟨A', B', u, hu, hr, rfl, rfl⟩ := ih _ (hn ▸ hlt) A₁ B₁ rfl h1
    refine ⟨A', B', p * u, mul_ne_zero (by exact_mod_cast hp.ne_zero) hu, hr, ?_, ?_⟩
    · rw [hA₁]; ring
    · rw [hB₁]; ring

public theorem w240277 : w691602 := by
  intro A B hD
  refine w290382 _ A B rfl ?_
  by_contra h
  push Not at h
  obtain ⟨rfl, rfl⟩ := h
  exact hD (by simp [w160820])

end w387988
