import P.M98170

namespace w439130.w611278

open w960567

private lemma w793230 (g : ℕ) : w269652 g ≤ (2 : ℝ) ^ (g * g) := by
  unfold w269652
  calc (4 / 3 : ℝ) ^ (g * (g - 1) / 2) ≤ (2 : ℝ) ^ (g * (g - 1) / 2) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ ≤ (2 : ℝ) ^ (g * g) := by
        apply pow_le_pow_right₀ (by norm_num)
        calc g * (g - 1) / 2 ≤ g * (g - 1) := Nat.div_le_self _ _
          _ ≤ g * g := Nat.mul_le_mul_left _ (Nat.sub_le _ _)

private lemma w501849 (g : ℕ) : g.factorial * g + 1 ≤ 2 ^ (g * g + g + 1) := by
  have hfac : g.factorial ≤ 2 ^ (g * g) :=
    calc g.factorial ≤ g ^ g := Nat.factorial_le_pow g
      _ ≤ (2 ^ g) ^ g := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
      _ = 2 ^ (g * g) := by rw [← pow_mul]
  have hg : g ≤ 2 ^ g := (Nat.lt_two_pow_self).le
  have hpos : 1 ≤ 2 ^ (g * g + g) := Nat.one_le_two_pow
  calc g.factorial * g + 1 ≤ 2 ^ (g * g) * 2 ^ g + 2 ^ (g * g + g) :=
        Nat.add_le_add (Nat.mul_le_mul hfac hg) hpos
    _ = 2 ^ (g * g + g + 1) := by rw [← pow_add, pow_succ]; ring

theorem w302484 : w390455 := by
  intro g
  unfold w234762
  apply le_min
  · unfold w620392
    have h2 : ((g.factorial * g + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (g * g + g + 1) := by
      exact_mod_cast w501849 g
    push_cast at h2
    apply one_div_le_one_div_of_le
      (mul_pos (by unfold w269652; positivity) (by positivity))
    calc w269652 g * ((g.factorial : ℝ) * g + 1)
        ≤ (2 : ℝ) ^ (g * g) * (2 : ℝ) ^ (g * g + g + 1) :=
          mul_le_mul (w793230 g) h2 (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (2 * g * g + g + 1) := by rw [← pow_add]; congr 1; ring
  · rw [one_div_le_one_div (by positivity) (by norm_num)]
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (2 * g * g + g + 1) := pow_le_pow_right₀ (by norm_num) (by omega)

end w439130.w611278

