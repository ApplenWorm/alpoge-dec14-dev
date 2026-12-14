module
public import P.M17592

public section

namespace w387988

open WithZero

variable {p : ℕ} [Fact p.Prime]

private lemma w636095 {x : ℚ} (hx : x ≠ 0) :
    Rat.padicValuation p x = exp (-padicValRat p x) := by
  simp [Rat.padicValuation, hx]

private lemma w829702 (x : ℚ) :
    Rat.padicValuation p x ≤ 1 ↔ w524469 p x := by
  unfold w524469
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [w636095 hx, ← exp_zero, exp_le_exp]
    omega

private lemma w388776 (x : ℚ) :
    Rat.padicValuation p x < 1 ↔ w157552 p x := by
  unfold w157552
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [w636095 hx, ← exp_zero, exp_lt_exp]
    simp only [hx, false_or]
    omega

private lemma w039454 {m : ℤ} (hm : m ≠ 0) :
    Rat.padicValuation p (m : ℚ) = exp (-(padicValInt p m : ℤ)) := by
  rw [w636095 (by exact_mod_cast hm), padicValRat.of_int]

private lemma w426357 (m : ℤ) (k : ℕ) :
    Rat.padicValuation p (m : ℚ) ≤ exp (-(k : ℤ)) ↔ (p : ℤ) ^ k ∣ m := by
  rw [padicValInt_dvd_iff]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [w039454 hm, exp_le_exp]
    simp only [hm, false_or]
    omega

private lemma w720996 (m : ℤ) : Rat.padicValuation p (m : ℚ) ≤ 1 := by
  rw [Rat.padicValuation_cast]
  exact Int.padicValuation_le_one p m

private lemma w774552 (m : ℤ) :
    Rat.padicValuation p (m : ℚ) < 1 ↔ (p : ℤ) ∣ m := by
  rw [Rat.padicValuation_cast, Int.padicValuation_lt_one_iff]

private lemma w604612 {m : ℤ} (h : ¬ (p : ℤ) ∣ m) :
    Rat.padicValuation p (m : ℚ) = 1 := by
  rw [Rat.padicValuation_cast, Int.padicValuation_eq_one_iff]
  exact h

private lemma w164417 (w729210 : 5 ≤ p) : Rat.padicValuation p 2 = 1 := by
  have h2 : (2 : ℚ) = ((2 : ℤ) : ℚ) := by norm_num
  rw [h2]
  refine w604612 fun h => ?_
  have := Int.le_of_dvd (by norm_num) h
  omega

private lemma w291845 (w729210 : 5 ≤ p) : Rat.padicValuation p 3 = 1 := by
  have h3 : (3 : ℚ) = ((3 : ℤ) : ℚ) := by norm_num
  rw [h3]
  refine w604612 fun h => ?_
  have := Int.le_of_dvd (by norm_num) h
  omega

private lemma w084513 {A B : ℤ} (P : w131508 A B) :
    w116991 p P ↔
      w829429 (Rat.padicValuation p) (A := (A : ℚ)) (B := (B : ℚ)) P := by
  cases P with
  | zero => exact Iff.rfl
  | some x y h =>
    show w524469 p x ∧ w157552 p y ∧ w157552 p (3 * x ^ 2 + A) ↔
      Rat.padicValuation p x ≤ 1 ∧ Rat.padicValuation p y < 1 ∧
        Rat.padicValuation p (3 * x ^ 2 + A) < 1
    rw [w829702, w388776,
      w388776]

private lemma w257661 {A B : ℤ} (w729210 : 5 ≤ p) (w105227 : (p : ℤ) ∣ w160820 A B)
    (w840784 : (p : ℤ) ∣ A) : (p : ℤ) ∣ B := by
  have w903077 : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have h := dvd_sub w105227 (dvd_mul_of_dvd_right (dvd_pow w840784 three_ne_zero) 4)
  rw [show w160820 A B - 4 * A ^ 3 = 3 ^ 3 * B ^ 2 by unfold w160820; ring] at h
  rcases w903077.dvd_or_dvd h with h | h
  · have := Int.le_of_dvd (by norm_num) (w903077.dvd_of_dvd_pow h)
    omega
  · exact w903077.dvd_of_dvd_pow h

theorem w278046 : w709532 := by
  intro h0 h1 h2
  refine ⟨?_, ?_, ?_⟩
  · intro A B _ p hp w729210 P Q hP hQ
    have : Fact p.Prime := ⟨hp⟩
    rw [w084513] at hP hQ ⊢
    exact h0 ℚ (Rat.padicValuation p) (A : ℚ) (B : ℚ) (w164417 w729210)
      (w291845 w729210) (w720996 A)
      (w720996 B) P Q hP hQ
  · intro A B hD p hp w729210 _ w840784 P
    have : Fact p.Prime := ⟨hp⟩
    rw [w084513]
    refine h1 ℚ (Rat.padicValuation p) (A : ℚ) (B : ℚ) (w164417 w729210)
      (w291845 w729210) (w604612 w840784)
      (w720996 B) (padicValInt p (w160820 A B)) ?_ P
    have hcast : 4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 = ((w160820 A B : ℤ) : ℚ) := by
      simp [w160820]
    rw [hcast, w039454 hD]
  · intro A B _ p hp w729210 w105227 w840784 w418967 P
    have : Fact p.Prime := ⟨hp⟩
    rw [w084513]
    refine h2 ℚ (Rat.padicValuation p) (A : ℚ) (B : ℚ) (w164417 w729210)
      (w291845 w729210) ((w774552 A).2 w840784)
      ((w774552 B).2 (w257661 w729210 w105227 w840784)) ?_ P
    rintro ⟨w848249, w515378⟩
    exact w418967 ⟨(w426357 A 4).1 w848249,
      (w426357 B 6).1 w515378⟩

end w387988
