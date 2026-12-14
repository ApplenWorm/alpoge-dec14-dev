module
public import P.M81457

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace w883580.Field.w993584
open w357961 w357961.w080701 w903466 w904492

variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem w846721 (s w : OnePoint K) (z : M.F) {ξ : w250134 p M} (hξ : ξ.w106031) :
    w628217.v748064 s z ξ - ξ.v201174 ≤ w530770 (ξ.v892529 w) z := by
  obtain ⟨b, hb⟩ : ∃ b : OnePoint K, b ≠ s := exists_ne s
  have h := w145365 p hb.symm z 0 hξ
  rw [w628217.w831344, w903466.w360789] at h
  have h2 := w628217.w024730 ξ (w628217.w220534 _ z) w
  rw [w628217.w714518] at h2
  linarith

end w883580.Field.w993584
