module
public import P.M83014

namespace w387988

private lemma w645844 (A B a b : ℤ) :
    w026787 A B ![a, b] 0 = a ^ 4 - 2 * A * a ^ 2 * b ^ 2 - 8 * B * a * b ^ 3 + A ^ 2 * b ^ 4 := by
  simp [w026787]

private lemma w175067 (A B a b : ℤ) :
    w026787 A B ![a, b] 1 = 4 * b * (a ^ 3 + A * a * b ^ 2 + B * b ^ 3) := by
  simp [w026787]

private lemma w859367 (A B a b : ℤ) :
    (12 * a ^ 2 * b + 16 * A * b ^ 3) * w026787 A B ![a, b] 0 +
      (-3 * a ^ 3 + 5 * A * a * b ^ 2 + 27 * B * b ^ 3) * w026787 A B ![a, b] 1 =
      4 * w160820 A B * b ^ 7 := by
  rw [w645844, w175067, w160820]
  ring

private lemma w074215 (A B a b : ℤ) :
    ((12 * A ^ 3 * B + 96 * B ^ 3) * b ^ 3 + (12 * A ^ 4 + 88 * A * B ^ 2) * a * b ^ 2 -
        4 * A ^ 2 * B * a ^ 2 * b + (16 * A ^ 3 + 108 * B ^ 2) * a ^ 3) * w026787 A B ![a, b] 0 +
      (-(3 * A ^ 5 + 24 * A ^ 2 * B ^ 2) * b ^ 3 + (26 * A ^ 3 * B + 192 * B ^ 3) * a * b ^ 2 +
        (5 * A ^ 4 + 32 * A * B ^ 2) * a ^ 2 * b + A ^ 2 * B * a ^ 3) * w026787 A B ![a, b] 1 =
      4 * w160820 A B * a ^ 7 := by
  rw [w645844, w175067, w160820]
  ring

public theorem w551002 : w648901 := by
  intro A B _ a b hab
  have hU : (Int.gcd (w026787 A B ![a, b] 0) (w026787 A B ![a, b] 1) : ℤ) ∣
      w026787 A B ![a, b] 0 := Int.gcd_dvd_left ..
  have hV : (Int.gcd (w026787 A B ![a, b] 0) (w026787 A B ![a, b] 1) : ℤ) ∣
      w026787 A B ![a, b] 1 := Int.gcd_dvd_right ..
  have ha := w074215 A B a b ▸
    dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
  have hb := w859367 A B a b ▸
    dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
  obtain ⟨u, v, huv⟩ := hab.pow (m := 7) (n := 7)
  have key : 4 * w160820 A B =
      u * (4 * w160820 A B * a ^ 7) + v * (4 * w160820 A B * b ^ 7) := by
    linear_combination (-(4 * w160820 A B)) * huv
  rw [key]
  exact dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _)

end w387988
