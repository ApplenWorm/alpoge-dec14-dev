import P.M33156

namespace w439130.v819083.w161328
open w439130.w906888 w439130.w906888.w487073

private theorem w515157 (w862524 : w155274) (F : Type) [Field F] [NumberField F] {B B' : ℕ}
    (h : B ≤ B') : v088870 B F ≤ v088870 B' F := by
  obtain ⟨-, hL⟩ := w862524 F
  obtain ⟨h1, hB, hm⟩ := hL B
  obtain ⟨-, hB', -⟩ := hL B'
  rw [hB, hB']
  exact mul_le_mul (by exact_mod_cast h) (hm B' h) (by linarith) (Nat.cast_nonneg _)

private theorem w904452 (w862524 : w155274) (F : Type) [Field F] [NumberField F] (B : ℕ) :
    (B : ℝ) ≤ v088870 B F := by
  obtain ⟨-, hL⟩ := w862524 F
  obtain ⟨h1, hB, -⟩ := hL B
  rw [hB]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) h1

private theorem w397162 (w862524 : w155274) (F : Type) [Field F] [NumberField F] (B c : ℕ) :
    (c : ℝ) * v088870 B F ≤ v088870 (c * B) F := by
  obtain ⟨-, hL⟩ := w862524 F
  obtain ⟨-, hB, hm⟩ := hL B
  obtain ⟨-, w536415, -⟩ := hL (c * B)
  rw [hB, w536415, ← mul_assoc]
  push_cast
  rcases Nat.eq_zero_or_pos c with hc | hc
  · subst hc
    simp
  · exact mul_le_mul_of_nonneg_left (hm _ (Nat.le_mul_of_pos_left B hc)) (by positivity)

theorem w583619 (w862524 : w155274) (F : Type) [Field F] [NumberField F] {m R a b : ℕ}
    (h : 2 * (m * a + (m + 2) * R) ≤ b) : (m : ℝ) * v088870 a F + (m + 2) * R ≤ v088870 b F := by
  set s := m * a + (m + 2) * R
  have h1 : (m : ℝ) * v088870 a F ≤ v088870 s F :=
    (w397162 w862524 F a m).trans (w515157 w862524 F (Nat.le_add_right _ _))
  have h2 : ((m : ℝ) + 2) * R ≤ v088870 s F := by
    have := w904452 w862524 F ((m + 2) * R)
    push_cast at this
    exact this.trans (w515157 w862524 F (Nat.le_add_left _ (m * a)))
  have h3 : ((2 : ℕ) : ℝ) * v088870 s F ≤ v088870 b F :=
    (w397162 w862524 F s 2).trans (w515157 w862524 F h)
  push_cast at h3
  linarith

theorem w370836 (w862524 : w155274) (F : Type) [Field F] [NumberField F] (B : ℕ) : 0 ≤ v088870 B F :=
  (Nat.cast_nonneg B).trans (w904452 w862524 F B)

end w439130.v819083.w161328
