import Mathlib

namespace v648205

namespace w052580

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

theorem w382296 {N : ℕ} [NeZero N] {p k : ℕ} (hp : p.Prime)
    (hk : 1 ≤ k) :
    ∑ χ : DirichletCharacter ℂ N, χ ((p ^ k : ℕ) : ZMod N) =
      if ¬ p ∣ N ∧ orderOf (p : ZMod N) ∣ k then (N.totient : ℂ) else 0 := by
  rw [Nat.cast_pow, DirichletCharacter.sum_characters_eq]
  by_cases w237598 : p ∣ N
  · have w713276 : ¬ ((p : ZMod N) ^ k = 1) := by
      intro h
      have hu : IsUnit (p : ZMod N) := IsUnit.of_pow_eq_one h (by omega)
      rw [ZMod.isUnit_iff_coprime] at hu
      exact (Nat.Prime.coprime_iff_not_dvd hp).1 hu w237598
    simp [w713276, w237598]
  · have hiff : (p : ZMod N) ^ k = 1 ↔ orderOf (p : ZMod N) ∣ k := orderOf_dvd_iff_pow_eq_one.symm
    by_cases h : orderOf (p : ZMod N) ∣ k
    · simp [hiff.2 h, w237598, h]
    · have h' : ¬ ((p : ZMod N) ^ k = 1) := fun e => h (hiff.1 e)
      simp [h', w237598, h]

end w052580

end v648205
