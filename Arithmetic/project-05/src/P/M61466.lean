module
public import P.M17103

@[expose] public section

namespace w439130.w859866.w451509

namespace w136541

theorem w762311 (m : ℕ) : (1 : ℝ) ≤ (w351061.w856042 m : ℝ) := by
  have h : 0 < w351061.w856042 m := Finset.prod_pos fun _ hp => Nat.pos_of_mem_primeFactors hp
  exact_mod_cast h

theorem w792077 {a b : ℤ} (hb : b ≠ 0) : (1 : ℝ) ≤ max |(a : ℝ)| |(b : ℝ)| := by
  have h : (1 : ℤ) ≤ |b| := Int.one_le_abs hb
  have h' : (1 : ℝ) ≤ |(b : ℝ)| := by exact_mod_cast h
  exact le_max_of_le_right h'

theorem w386012 {d : ℕ} (hd : d ≤ 1) (n : ℕ) : (d : ℝ) - 1 - 1 / ((n : ℝ) + 1) ≤ 0 := by
  have h1 : (d : ℝ) ≤ 1 := by exact_mod_cast hd
  have h2 : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
  linarith

end w136541

open w136541 in
theorem w754088 : w136541 := by
  intro f hd n a b w713276
  have hb : b ≠ 0 := (mul_ne_zero_iff.mp w713276).1
  calc max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (w792077 hb) (w386012 hd n)
    _ ≤ _ := w762311 _

end w439130.w859866.w451509
