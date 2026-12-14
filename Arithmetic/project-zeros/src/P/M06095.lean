module
public import Mathlib

@[expose] public section

namespace w920300.w403676.Loc.w139252.Poly

open Polynomial

private theorem w836730 {P Q : ℤ[X]} {b : ℕ} (h : (X : ℤ[X]) ^ b ∣ P - Q) :
    ∀ i < b, P.coeff i = Q.coeff i := by
  intro i hi
  obtain ⟨u, hu⟩ := h
  have h0 : (P - Q).coeff i = 0 := by
    rw [hu, coeff_X_pow_mul', if_neg (by omega)]
  rw [coeff_sub, sub_eq_zero] at h0
  exact h0

theorem w607297 (p : ℤ[X]) (b : ℕ) :
    ∃ r : ℤ[X], ∀ i < b, (p * r).coeff i = if i = 0 then p.coeff 0 ^ b else 0 := by
  set u : ℤ[X] := -(divX p * X) with hu
  have hp : p = C (p.coeff 0) - u := by
    rw [hu, sub_neg_eq_add, add_comm, divX_mul_X_add]
  refine ⟨∑ i ∈ Finset.range b, C (p.coeff 0) ^ i * u ^ (b - 1 - i), fun i hi => ?_⟩
  have w969259 : p * ∑ i ∈ Finset.range b, C (p.coeff 0) ^ i * u ^ (b - 1 - i) =
      C (p.coeff 0) ^ b - u ^ b := by
    have h := geom_sum₂_mul (C (p.coeff 0)) u b
    rw [← hp] at h
    rw [mul_comm]
    exact h
  have hdvd : (X : ℤ[X]) ^ b ∣ p * ∑ i ∈ Finset.range b, C (p.coeff 0) ^ i * u ^ (b - 1 - i) -
      C (p.coeff 0 ^ b) := by
    rw [w969259, C_pow, sub_sub_cancel_left]
    refine (pow_dvd_pow_of_dvd ?_ b).neg_right
    exact ⟨-divX p, by rw [hu]; ring⟩
  rw [w836730 hdvd i hi, coeff_C]

theorem w934572 (f : ℤ[X]) {b k : ℕ} (w051119 : b ≤ k) :
    ∃ q : ℤ[X], q.coeff 0 = f.coeff 0 ^ (b - 1) ∧
      ∀ i < b, (f ^ k).coeff i = (C (f.coeff 0 ^ (k + 1 - b)) * q).coeff i := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · exact ⟨1, by simp, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  set g : ℤ[X] := divX f * X with hg
  have hf : f = g + C (f.coeff 0) := by rw [hg, divX_mul_X_add]
  refine ⟨∑ i ∈ Finset.range b, C ((k.choose i : ℤ) * f.coeff 0 ^ (b - 1 - i)) * g ^ i, ?_, ?_⟩
  · rw [finset_sum_coeff, Finset.sum_eq_single 0]
    · simp only [coeff_C_mul, pow_zero, coeff_one_zero, mul_one, Nat.choose_zero_right, Nat.cast_one,
        one_mul, Nat.sub_zero, coeff_C_zero]
    · intro i _ w802658
      rw [coeff_C_mul]
      have : (g ^ i).coeff 0 = 0 := by
        rw [hg, mul_pow, coeff_mul_X_pow', if_neg (by omega)]
      rw [this, mul_zero]
    · intro h0; exact absurd (Finset.mem_range.2 hb) h0
  · refine w836730 ?_
    have hsplit := Finset.sum_range_add_sum_Ico
      (fun m => g ^ m * C (f.coeff 0) ^ (k - m) * (k.choose m : ℤ[X])) (by omega : b ≤ k + 1)
    have hhead : C (f.coeff 0 ^ (k + 1 - b)) *
        ∑ i ∈ Finset.range b, C ((k.choose i : ℤ) * f.coeff 0 ^ (b - 1 - i)) * g ^ i =
        ∑ m ∈ Finset.range b, g ^ m * C (f.coeff 0) ^ (k - m) * (k.choose m : ℤ[X]) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' : m < b := Finset.mem_range.1 hm
      have he : f.coeff 0 ^ (k + 1 - b) * f.coeff 0 ^ (b - 1 - m) = f.coeff 0 ^ (k - m) := by
        rw [← pow_add]; congr 1; omega
      rw [← C_pow, ← Polynomial.C_eq_natCast, ← mul_assoc, ← C_mul]
      rw [show f.coeff 0 ^ (k + 1 - b) * ((k.choose m : ℤ) * f.coeff 0 ^ (b - 1 - m)) =
        (k.choose m : ℤ) * f.coeff 0 ^ (k - m) by rw [← he]; ring]
      rw [C_mul]
      push_cast
      ring
    rw [hhead, show f ^ k = (g + C (f.coeff 0)) ^ k from congrArg (· ^ k) hf, add_pow, ← hsplit,
      add_sub_cancel_left]
    refine Finset.dvd_sum fun m hm => ?_
    have w367314 : b ≤ m := (Finset.mem_Ico.1 hm).1
    refine Dvd.dvd.mul_right (Dvd.dvd.mul_right ?_ _) _
    rw [hg, mul_pow]
    exact (pow_dvd_pow X w367314).mul_left _

end w920300.w403676.Loc.w139252.Poly
