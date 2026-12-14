module
public import P.M00949

@[expose] public section

namespace w439130.w859866.w451509
open Polynomial

namespace w211488

private lemma w582524 {f : ℤ[X]} {r H : ℕ} (hr : 1 ≤ r) (hH : ∀ i, |f.coeff i| ≤ (H : ℤ)) (i : ℕ) :
    |f.coeff i| ≤ ((r * H : ℕ) : ℤ) :=
  (hH i).trans (by exact_mod_cast Nat.le_mul_of_pos_left H hr)

private lemma w025489 {f : ℤ[X]} {H : ℕ} (hH : ∀ i, |f.coeff i| ≤ (H : ℤ)) (i : ℕ) :
    |(derivative f).coeff i| ≤ ((f.natDegree * H : ℕ) : ℤ) := by
  rw [coeff_derivative]
  by_cases hi : f.natDegree < i + 1
  · rw [coeff_eq_zero_of_natDegree_lt hi, zero_mul, abs_zero]
    positivity
  · rw [not_lt] at hi
    have h1 : |((i : ℤ) + 1)| = ((i + 1 : ℕ) : ℤ) := by
      rw [abs_of_nonneg (by positivity)]
      push_cast
      ring
    have h2 : ((i + 1 : ℕ) : ℤ) ≤ (f.natDegree : ℤ) := by exact_mod_cast hi
    calc |f.coeff (i + 1) * ((i : ℤ) + 1)| = |f.coeff (i + 1)| * ((i + 1 : ℕ) : ℤ) := by
          rw [abs_mul, h1]
      _ ≤ (H : ℤ) * (f.natDegree : ℤ) :=
          mul_le_mul (hH _) h2 (by positivity) (by positivity)
      _ = ((f.natDegree * H : ℕ) : ℤ) := by push_cast; ring

private lemma w481262 (r H : ℕ) :
    (r + (r - 1)).factorial * (r * H) ^ (r + (r - 1)) ≤ w786390 r H := by
  unfold w786390
  have hle : r + (r - 1) ≤ 2 * r := by omega
  refine Nat.mul_le_mul (Nat.factorial_le hle) ?_
  calc (r * H) ^ (r + (r - 1)) ≤ (r * H + 1) ^ (r + (r - 1)) := Nat.pow_le_pow_left (Nat.le_succ _) _
    _ ≤ (r * H + 1) ^ (2 * r) := Nat.pow_le_pow_right (Nat.succ_pos _) hle

end w211488

open w211488 in
theorem w318378 (hB : w252112) (hA : w442835) : w211488 := by
  intro f hsep hr H hH
  obtain ⟨w713276, u, w, huw⟩ := hB f hsep hr
  refine ⟨u, w, _, w713276, ?_, huw⟩
  have hD := hA f (derivative f) f.natDegree (f.natDegree - 1) (f.natDegree * H) le_rfl
    (natDegree_derivative_le f) (w582524 hr hH) (w025489 hH)
  exact hD.trans (by exact_mod_cast w481262 f.natDegree H)

end w439130.w859866.w451509
