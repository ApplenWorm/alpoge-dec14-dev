import P.M18618
import P.M84837

namespace w439130.w906888.w682013

private theorem w880156 {z : ℝ} (hz : 0 ≤ z) :
    z / 2 ≤ z - Real.log (w140411.v490912 z) ∧
      z - Real.log (w140411.v490912 z) ≤ z / 2 + Real.log 2 := by
  have hm : w140411.v490912 z = ⌊Real.exp (z / 2)⌋₊ := rfl
  have hy0 : 0 < Real.exp (z / 2) := Real.exp_pos _
  have hy1 : 1 ≤ Real.exp (z / 2) := Real.one_le_exp (by positivity)
  have hm1 : (1 : ℝ) ≤ w140411.v490912 z := by
    rw [hm]
    exact_mod_cast Nat.le_floor (by simpa using hy1)
  have w508645 : (w140411.v490912 z : ℝ) ≤ Real.exp (z / 2) := by
    rw [hm]
    exact Nat.floor_le hy0.le
  have w895458 : Real.exp (z / 2) < w140411.v490912 z + 1 := by
    rw [hm]
    exact Nat.lt_floor_add_one _
  have w463900 : Real.log (Real.exp (z / 2)) = z / 2 := Real.log_exp _
  constructor
  · have := Real.log_le_log (by linarith) w508645
    linarith
  · have h2 : Real.exp (z / 2) / 2 ≤ w140411.v490912 z := by linarith
    have := Real.log_le_log (by positivity) h2
    rw [Real.log_div hy0.ne' two_ne_zero] at this
    linarith

private theorem w024223 (x : ℝ) :
    ∀ (p : ℕ) (z : ℝ), (w140411.w926195 x p z).card ≤ 2 ^ p
  | 0, z => by simp [w140411.w926195]
  | p + 1, z => by
    simp only [w140411.w926195]
    rw [pow_succ, mul_two]
    exact (Finset.card_union_le _ _).trans
      (add_le_add (w024223 x p _) (w024223 x p _))

private theorem w700573 {x : ℝ} (hx : 1 ≤ x) (p : ℕ) :
    ∀ z : ℝ, 0 ≤ z → ∀ z' ∈ w140411.w926195 x p z,
      z ≤ 2 ^ p * z' ∧ 2 ^ p * z' ≤ z + 6 * x * (2 ^ p - 1) := by
  induction p with
  | zero =>
    intro z _ z' hz'
    simp only [w140411.w926195, Finset.mem_singleton] at hz'
    subst hz'
    simp
  | succ p ih =>
    intro z hz z' hz'
    have step : ∀ w : ℝ, z / 2 ≤ w → w ≤ z / 2 + 3 * x → z' ∈ w140411.w926195 x p w →
        z ≤ 2 ^ (p + 1) * z' ∧ 2 ^ (p + 1) * z' ≤ z + 6 * x * (2 ^ (p + 1) - 1) := by
      intro w hw₁ hw₂ hw
      obtain ⟨h₁, h₂⟩ := ih w (by linarith) z' hw
      rw [pow_succ', mul_assoc]
      constructor <;> linarith
    simp only [w140411.w926195, Finset.mem_union] at hz'
    obtain ⟨h₁, h₂⟩ := w880156 hz
    rcases hz' with hz' | hz'
    · exact step _ (by linarith) le_rfl hz'
    · exact step _ h₁ (by linarith [Real.log_two_lt_d9]) hz'

theorem w057901 : w092376 := by
  intro x p z hx hz
  refine ⟨w024223 x p z, fun z' hz' => ?_⟩
  obtain ⟨h₁, h₂⟩ := w700573 hx p z hz z' hz'
  have hp : (0 : ℝ) < 2 ^ p := by positivity
  constructor
  · rw [div_le_iff₀ hp]
    linarith
  · calc z' = 2 ^ p * z' / 2 ^ p := by field_simp
      _ ≤ (z + 6 * x * 2 ^ p) / 2 ^ p := by gcongr; linarith
      _ = z / 2 ^ p + 6 * x := by field_simp

end w439130.w906888.w682013
