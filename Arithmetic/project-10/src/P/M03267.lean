module

public import P.M74365

@[expose] public section

namespace w387988.w304991

open Real

private theorem w374270 {A B : ℤ} {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hA : (p : ℤ) ∣ A) (hD : (p : ℤ) ∣ w160820 A B) : (p : ℤ) ^ 2 ∣ w160820 A B := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have w667624 : (p : ℤ) ^ 2 ∣ A ^ 3 := (pow_dvd_pow _ (by norm_num)).trans (pow_dvd_pow_of_dvd hA 3)
  have w227544 : (p : ℤ) ∣ 27 * B ^ 2 := by
    have := dvd_sub hD (dvd_mul_of_dvd_right (dvd_pow hA (by norm_num : 3 ≠ 0)) 4)
    simpa [w160820] using this
  have hB : (p : ℤ) ∣ B := by
    rcases hpz.dvd_or_dvd w227544 with h | h
    · have w353514 : p ∣ 3 ^ 3 := by exact_mod_cast h
      have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow w353514)
      omega
    · exact hpz.dvd_of_dvd_pow h
  exact dvd_add (dvd_mul_of_dvd_right w667624 4) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hB 2) 27)

private theorem w519566 {A B : ℤ} (hD : w160820 A B ≠ 0) :
    w825106 A B ∣ (w160820 A B).natAbs := by
  set N := (w160820 A B).natAbs
  have hN : N ≠ 0 := Int.natAbs_ne_zero.mpr hD
  calc w825106 A B ∣ ∏ p ∈ N.primeFactors with 5 ≤ p, p ^ N.factorization p := by
        refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
        obtain ⟨⟨hpp, w237598, -⟩, h5⟩ := Finset.mem_filter.mp hp |>.imp_left Nat.mem_primeFactors.mp
        split_ifs with hA
        · have hsq := Int.natAbs_dvd_natAbs.mpr
            (w374270 hpp h5 hA (Int.ofNat_dvd_left.mpr w237598))
          rw [Int.natAbs_pow, Int.natAbs_natCast] at hsq
          exact pow_dvd_pow p ((hpp.pow_dvd_iff_le_factorization hN).mp hsq)
        · exact dvd_pow_self p (hpp.factorization_pos_of_dvd hN w237598).ne'
    _ ∣ ∏ p ∈ N.primeFactors, p ^ N.factorization p :=
        Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
    _ = N := Nat.prod_factorization_pow_eq_self hN

private theorem w529549 {σ A B : ℤ} {X : ℝ} (hσ : σ = 1 ∨ σ = -1) (hX : 1 ≤ X)
    (w418967 : w102580 A B) (hpos : 0 < σ * w160820 A B)
    (hle : ((σ * w160820 A B : ℤ) : ℝ) ≤ X) (hA : X ^ 2 < ((|A| ^ 3 : ℤ) : ℝ)) :
    w706682 X (X ^ 2) A B := by
  have habs : |w160820 A B| = σ * w160820 A B := by
    rcases hσ with rfl | rfl
    · rw [one_mul] at hpos ⊢; exact abs_of_pos hpos
    · rw [neg_one_mul] at hpos ⊢; exact abs_of_neg (neg_pos.mp hpos)
  have hDX : ((|w160820 A B| : ℤ) : ℝ) ≤ X := habs ▸ hle
  have w657749 : X ≤ X ^ 2 := by nlinarith
  have hD0 : w160820 A B ≠ 0 := by rintro h; simp [h] at hpos
  push_cast at hA
  have w671926 : A ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero, abs_zero] at hA
    nlinarith
  have hB0 : B ≠ 0 := by
    rintro rfl
    have h4 : |w160820 A 0| = 4 * |A| ^ 3 := by simp [w160820, abs_mul, abs_pow]
    rw [h4] at hDX
    push_cast at hDX
    nlinarith [pow_nonneg (abs_nonneg (A : ℝ)) 3]
  refine ⟨w418967, w671926, hB0, hD0, ?_, ?_⟩
  · have h1 : w825106 A B ≤ (w160820 A B).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hD0) (w519566 hD0)
    calc (w825106 A B : ℝ) ≤ ((w160820 A B).natAbs : ℝ) := by exact_mod_cast h1
      _ = ((|w160820 A B| : ℤ) : ℝ) := by rw [Nat.cast_natAbs]
      _ ≤ X := hDX
  · calc X ^ 2 ≤ |(A : ℝ)| ^ 3 := hA.le
      _ = ((A.natAbs ^ 3 : ℕ) : ℝ) := by push_cast [Nat.cast_natAbs]; rfl
      _ ≤ w326043 A B := by exact_mod_cast le_max_left _ _

theorem w932246 : w921370 := by
  intro C hC σ hσ n X hX S hS
  have w966046 : 0 < X := zero_lt_one.trans_le hX
  have hbound := hC n X (X ^ 2) hX (one_le_pow₀ hX) S fun q hq =>
    w529549 hσ hX (hS q hq).1 (hS q hq).2.1 (hS q hq).2.2.1 (hS q hq).2.2.2
  calc (S.card : ℝ) ≤ C n * X ^ (1 + 1 / ((n : ℝ) + 1)) * (X ^ 2) ^ (-(1 : ℝ) / 6) := hbound
    _ = C n * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1)) := by
      rw [mul_assoc, ← rpow_natCast X 2, ← rpow_mul w966046.le, ← rpow_add w966046]
      congr 2
      push_cast
      ring

end w387988.w304991
