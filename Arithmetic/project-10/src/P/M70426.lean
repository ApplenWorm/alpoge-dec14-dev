module
public import P.M38247

@[expose] public section

namespace w387988.w007212

open w387988.w304991

private lemma w407192 (n : ℕ) :
    ∀ A B : ℤ, A.natAbs + B.natAbs = n → (A ≠ 0 ∨ B ≠ 0) → ∃ (d : ℕ) (A' B' : ℤ), 1 ≤ d ∧
      A = (d : ℤ) ^ 4 * A' ∧ B = (d : ℤ) ^ 6 * B' ∧ w102580 A' B' := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A B hn hAB
  by_cases w418967 : w102580 A B
  · exact ⟨1, A, B, le_rfl, by simp, by simp, w418967⟩
  simp only [w102580, not_forall, not_not] at w418967
  obtain ⟨p, hp, ⟨A₁, rfl⟩, ⟨B₁, rfl⟩⟩ := w418967
  have w713276 : A₁ ≠ 0 ∨ B₁ ≠ 0 := hAB.imp right_ne_zero_of_mul right_ne_zero_of_mul
  have h4 : 1 < p ^ 4 := Nat.one_lt_pow (by norm_num) hp.one_lt
  have w911673 : 1 < p ^ 6 := Nat.one_lt_pow (by norm_num) hp.one_lt
  have hlt : A₁.natAbs + B₁.natAbs < n := by
    subst hn
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    rcases w713276 with hA | hB
    · have := lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hA) h4
      have := Nat.le_mul_of_pos_left B₁.natAbs (by omega : 0 < p ^ 6)
      omega
    · have := Nat.le_mul_of_pos_left A₁.natAbs (by omega : 0 < p ^ 4)
      have := lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hB) w911673
      omega
  obtain ⟨d, A', B', hd, rfl, rfl, hr⟩ := ih _ hlt A₁ B₁ rfl w713276
  exact ⟨p * d, A', B', Nat.mul_pos hp.pos hd, by push_cast; ring, by push_cast; ring, hr⟩

theorem w414690 : w778025 := by
  intro A B hD
  refine w407192 _ A B rfl ?_
  by_contra h
  simp only [not_or, not_not] at h
  obtain ⟨rfl, rfl⟩ := h
  simp [w160820] at hD

end w387988.w007212
