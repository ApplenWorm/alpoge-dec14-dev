module

public import P.M18009
public import P.M94480

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w046837

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

open Classical

variable {w : w883580.w178017}

theorem w298961 {sc : w816080} (hT : w648824.w841544 sc) {q : ℕ} [NeZero q] {p : ℕ → ℝ → ℝ≥0}
    (hq : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : ∃ (Q : ℕ) (_ : NeZero Q), (q : ℝ) * sc.T ^ 10 ≤ Q ∧ Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      Nonempty (w.w514595 sc Q p))
    (ζ : w551197 w sc q p) (J : w.w514595 sc q p) :
    w623087 ζ.tow889322 J.tow223076.tow889322 (2 / sc.T) ∧ w623087 J.tow223076.tow889322 ζ.tow889322 (2 / sc.T) := by
  obtain ⟨Q, _, hQq, w869645, ⟨w755196⟩⟩ := hQ
  obtain ⟨w529600, w964087, -⟩ := w648824.w985539 hT hq J
  have h1 := w648824.w831460 hQq w869645 w755196 ζ w529600
  rw [w964087] at h1
  refine ⟨h1, fun X hX => ?_⟩
  rw [dist_comm]
  exact h1 X hX

end w920300.v599355.w046837
