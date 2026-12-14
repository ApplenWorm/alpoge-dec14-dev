module
public import P.M83014

public section

namespace w387988

open WeierstrassCurve

private theorem w971669 {A B a b : ℤ} {p : ℕ} (hp : p.Prime) (w729210 : 5 ≤ p)
    (hab : IsCoprime a b) (hU : (p : ℤ) ∣ w026787 A B ![a, b] 0)
    (hV : (p : ℤ) ∣ w026787 A B ![a, b] 1) :
    ¬ (p : ℤ) ∣ b ∧ (p : ℤ) ∣ a ^ 3 + A * a * b ^ 2 + B * b ^ 3 ∧
      (p : ℤ) ∣ 3 * a ^ 2 + A * b ^ 2 := by
  have w903077 : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  simp only [w026787, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_id] at hU hV
  have hb : ¬ (p : ℤ) ∣ b := by
    intro hb
    have ha4 : (p : ℤ) ∣ a ^ 4 := by
      have : a ^ 4 = (a ^ 4 - 2 * A * a ^ 2 * b ^ 2 - 8 * B * a * b ^ 3 + A ^ 2 * b ^ 4) +
          b * (2 * A * a ^ 2 * b + 8 * B * a * b ^ 2 - A ^ 2 * b ^ 3) := by ring
      rw [this]
      exact dvd_add hU (dvd_mul_of_dvd_left hb _)
    exact w903077.not_isUnit (hab.isUnit_of_dvd' (w903077.dvd_of_dvd_pow ha4) hb)
  have hF : (p : ℤ) ∣ a ^ 3 + A * a * b ^ 2 + B * b ^ 3 := by
    rcases w903077.dvd_or_dvd hV with w040426 | hF
    · rcases w903077.dvd_or_dvd w040426 with h4 | h
      · have : p ∣ 4 := by exact_mod_cast h4
        exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
      · exact absurd h hb
    · exact hF
  refine ⟨hb, hF, w903077.dvd_of_dvd_pow (n := 2) ?_⟩
  have : (3 * a ^ 2 + A * b ^ 2) ^ 2 =
      (a ^ 4 - 2 * A * a ^ 2 * b ^ 2 - 8 * B * a * b ^ 3 + A ^ 2 * b ^ 4) +
        8 * a * (a ^ 3 + A * a * b ^ 2 + B * b ^ 3) := by ring
  rw [this]
  exact dvd_add hU (dvd_mul_of_dvd_right hF _)

private theorem w378851 {p : ℕ} [Fact p.Prime] {q : ℚ} {n b : ℤ}
    {k : ℕ} (hb : ¬ (p : ℤ) ∣ b) (h : q * (b : ℚ) ^ k = n) :
    w524469 p q ∧ ((p : ℤ) ∣ n → w157552 p q) := by
  rcases eq_or_ne q 0 with rfl | hq
  · exact ⟨by simp [w524469], fun _ => Or.inl rfl⟩
  have w055743 : b ≠ 0 := by rintro rfl; exact hb (dvd_zero _)
  have w959584 : (b : ℚ) ≠ 0 := by exact_mod_cast w055743
  have w107972 : padicValRat p q = padicValInt p n := by
    rw [← padicValRat.of_int, ← h, padicValRat.mul hq (pow_ne_zero _ w959584),
      padicValRat.pow, padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hb]
    simp
  refine ⟨by rw [w524469, w107972]; exact_mod_cast Nat.zero_le _, fun hn => Or.inr ?_⟩
  have w143865 : n ≠ 0 := by
    rintro rfl
    simp [hq, w959584] at h
  rw [w107972]
  have := (padicValInt_dvd_iff (p := p) 1 n).mp (by simpa using hn)
  rcases this with h0 | h1
  · exact absurd h0 w143865
  · exact_mod_cast h1

theorem w951724 : w781043 := by
  intro A B _ p hp w729210 P hP a b hab ⟨t, ht⟩ hdvd
  have := Fact.mk hp
  have hU : (p : ℤ) ∣ w026787 A B ![a, b] 0 := hdvd.trans (Int.gcd_dvd_left _ _)
  have hV : (p : ℤ) ∣ w026787 A B ![a, b] 1 := hdvd.trans (Int.gcd_dvd_right _ _)
  obtain ⟨hb, hF, hG⟩ := w971669 hp w729210 hab hU hV
  have w846707 := congrFun ht 0
  have w038255 := congrFun ht 1
  cases P with
  | zero =>
    have w055743 : (b : ℚ) = 0 := by simpa [Affine.Point.xRep] using w038255
    exact hb (by rw [show b = 0 by exact_mod_cast w055743]; exact dvd_zero _)
  | some x y h =>
    simp only [Affine.Point.xRep_some, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.smul_apply, smul_eq_mul, mul_one] at w846707 w038255
    have w055743 : (b : ℚ) ≠ 0 := by
      intro h0
      exact hb (by rw [show b = 0 by exact_mod_cast h0]; exact dvd_zero _)
    have hx : x * (b : ℚ) ^ 1 = a := by rw [w846707, w038255]; ring
    have hy : y ^ 2 * (b : ℚ) ^ 3 = ((a ^ 3 + A * a * b ^ 2 + B * b ^ 3 : ℤ) : ℚ) := by
      have he := (Affine.equation_iff x y).mp h.1
      simp only [w923474] at he
      have hy2 : y ^ 2 = x ^ 3 + A * x + B := by linear_combination he
      rw [hy2]
      push_cast
      rw [← hx]
      ring
    have hg : (3 * x ^ 2 + A) * (b : ℚ) ^ 2 = ((3 * a ^ 2 + A * b ^ 2 : ℤ) : ℚ) := by
      push_cast
      rw [← hx]
      ring
    refine hP ⟨(w378851 hb hx).1, ?_,
      (w378851 hb hg).2 hG⟩
    rcases (w378851 hb hy).2 hF with h0 | hpos
    · exact Or.inl (pow_eq_zero_iff (by norm_num) |>.mp h0)
    · refine Or.inr ?_
      rw [padicValRat.pow] at hpos
      push_cast at hpos
      omega

end w387988

end
