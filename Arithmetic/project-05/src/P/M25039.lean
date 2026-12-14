module
public import P.M46566

@[expose] public section

namespace w439130.w409989.w451509

private theorem w083888 {d g : ℕ} (hg : 0 < g) (h : d * g ∣ g) : d = 1 := by
  have h1 : d * g ∣ 1 * g := by rwa [one_mul]
  exact Nat.dvd_one.mp (Nat.dvd_of_mul_dvd_mul_right hg h1)

private theorem w398267 {a g A d : ℕ} (ha : a = g * A) (hd : d ∣ A) : d * g ∣ a := by
  rw [ha, mul_comm g A]
  exact Nat.mul_dvd_mul_right hd g

theorem w732769 : w213096 := by
  intro N a b a' b' _ ha _ _ _ h
  set g := Nat.gcd (Nat.gcd a b) (Nat.gcd a' b') with w799495
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ ha)
  have hga : g ∣ a := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have hgb : g ∣ b := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have w854799 : g ∣ a' := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have w008930 : g ∣ b' := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  have w986238 : a = g * (a / g) := (Nat.mul_div_cancel' hga).symm
  have w779527 : b = g * (b / g) := (Nat.mul_div_cancel' hgb).symm
  have ea' : a' = g * (a' / g) := (Nat.mul_div_cancel' w854799).symm
  have eb' : b' = g * (b' / g) := (Nat.mul_div_cancel' w008930).symm
  refine ⟨g, a / g, b / g, a' / g, b' / g, hg, w986238, w779527, ea', eb', ?_, ?_⟩
  · intro d w143579 w600512 w352995 w312564
    apply w083888 hg
    rw [w799495]
    exact Nat.dvd_gcd (Nat.dvd_gcd (w398267 w986238 w143579) (w398267 w779527 w600512))
      (Nat.dvd_gcd (w398267 ea' w352995) (w398267 eb' w312564))
  · apply Nat.eq_of_mul_eq_mul_left (pow_pos hg N)
    rw [mul_add, mul_add, ← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow, ← w986238, ← w779527, ← ea', ← eb']
    exact h

end w439130.w409989.w451509
