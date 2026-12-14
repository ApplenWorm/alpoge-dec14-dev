module

public import P.M01166

public section

namespace w439130.w250134.v370472

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]

private lemma w332148 (x : WittVector p k) (m : ℕ) : (x ^ m).coeff 0 = x.coeff 0 ^ m := by
  simpa using map_pow WittVector.constantCoeff x m

variable [CharP k p]

private lemma w562500 (hW : w873788) (x y : WittVector p k) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 := by
  rw [(hW p k x y).2, CharP.cast_eq_zero, zero_mul, zero_mul, add_zero]

private lemma w019236 (hW : w873788) {x y : WittVector p k} (hx : x.coeff 0 ≠ 0)
    (hy : y.coeff 0 ≠ 0) : w285178 p (x * y) = w285178 p x + w285178 p y := by
  simp only [w285178, w562500 hW, WittVector.mul_coeff_zero]
  field_simp
  ring

private lemma w193889 (hW : w873788) {x : WittVector p k} (hx : x.coeff 0 ≠ 0) (m : ℕ) :
    w285178 p (x ^ m) = m * w285178 p x := by
  induction m with
  | zero => simp [w285178]
  | succ m ih =>
    rw [pow_succ, w019236 hW (by rw [w332148]; exact pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem w759895 : w579533 := by
  intro hW p _ k _ _ u y y' ρ m n hu hρ hy
  have hy₀ : y.coeff 0 * y'.coeff 0 = u.coeff 0 := by rw [← WittVector.mul_coeff_zero, hy]
  have hy0 : y.coeff 0 ≠ 0 := left_ne_zero_of_mul (hy₀ ▸ hu)
  have w782155 : y'.coeff 0 ≠ 0 := right_ne_zero_of_mul (hy₀ ▸ hu)
  have w150613 : ρ.coeff 0 * u.coeff 0 ^ m = u.coeff 0 ^ n * y.coeff 0 := by
    rw [← w332148, ← w332148, ← WittVector.mul_coeff_zero,
      ← WittVector.mul_coeff_zero, hρ]
  have w401770 : ρ.coeff 0 ≠ 0 := by
    rintro h
    rw [h, zero_mul] at w150613
    exact mul_ne_zero (pow_ne_zero _ hu) hy0 w150613.symm
  have hL := congrArg (w285178 p) hρ
  rw [w019236 hW w401770 (by rw [w332148]; exact pow_ne_zero _ hu),
    w019236 hW (by rw [w332148]; exact pow_ne_zero _ hu) hy0,
    w193889 hW hu, w193889 hW hu] at hL
  have w072143 : w285178 p ρ = (n - m) * w285178 p u + w285178 p y := by linear_combination hL
  rw [w072143]
  simp only [w285178]
  rw [← hy₀]
  field_simp
  ring

end w439130.w250134.v370472
