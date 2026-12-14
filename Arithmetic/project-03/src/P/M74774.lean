import P.M15561
import P.M93374
import P.M06476

namespace w892023

open w217432 w123946 w242173.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : w870640} [NumberField M] {E : ℚ → w340002} {θ : w811617 n → w340002}
  {Φ : v419327 M →* AddMonoid.End (w811617 n ⧸ w829584 n)} {e : w340002 →+* ℂ} {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (w811617 n)} {R : Finset (w811617 n)} {F : V n → ℂ}

theorem w367101 (t : ℚ) : ex (2 * t : ℚ) = 1 ↔ ∃ z : ℤ, t = z := by
  rw [ex, Complex.exp_eq_one_iff]
  refine exists_congr fun z => ?_
  have : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  rw [← Rat.cast_inj (α := ℂ)]
  push_cast
  exact ⟨fun h => mul_right_cancel₀ this (by linear_combination h),
    fun h => by linear_combination (2 * Real.pi * Complex.I : ℂ) * h⟩

noncomputable def w435612 (n : Type) [Fintype n] : w811617 n →ₗ[ℚ] w811617 n →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ w419095 (fun _ _ _ => by simp [w419095]; ring) (fun _ _ _ => by simp [w419095]; ring)
    (fun _ _ _ => by simp [w419095]; ring) (fun _ _ _ => by simp [w419095]; ring)

omit [DecidableEq n] in
theorem w475927 (a b : w811617 n) : w419095 a b = w435612 n a b := rfl

theorem w255456 {a : w811617 n} (h : ∀ b ∈ w829584 n, ∃ z : ℤ, w419095 a b = z) : a ∈ w829584 n := by
  have o : ∀ i j : n, ∃ z : ℤ, (Pi.single i 1 : n → ℚ) j = z := fun i j =>
    ⟨if j = i then 1 else 0, by simp [Pi.single_apply]⟩
  refine w938414.v509008.2 ⟨fun i => ?_, fun i => ?_⟩
  · simpa [w419095] using h (0, Pi.single i 1) (w938414.v509008.2 ⟨fun _ => ⟨0, by simp⟩, o i⟩)
  · obtain ⟨z, hz⟩ := h (Pi.single i 1, 0) (w938414.v509008.2 ⟨o i, fun _ => ⟨0, by simp⟩⟩)
    exact ⟨-z, by simpa [w419095, neg_eq_iff_eq_neg] using hz⟩

end w892023
