import P.M86554
import P.M58841

noncomputable section

namespace w439130.w893729

open Module w902588
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (X : Frame Ω F) (b : Valuation Ω ℝ≥0)

section

variable {S : w753444 L} (M : w289150 Ω F S) (P : Finset S.w931005)

def w717762 : Set F := {η | η ∈ X.R 2 0 ∧ w460837 X 2 b η ≤ 1 ∧ ∀ β ∈ P, ∃ a ∈ M.v129527 β, ∃ a' ∈ M.v129527 β,
  η * M.gen X β ^ 2 = M.par β * a + M.par (S.w224517 β) * a'}

structure w740853 : Prop where
  model : w887255 X b M
  sub : P ⊆ S.v259673
  gen : ∀ β : S.w931005, ∃ s ∈ X.R 3 0, w460837 X 3 b s ≤ 1 ∧ β.2.val (M.red β.1 (s * M.gen X β ^ 3)) ≠ 0
  free : ∀ β ∈ P, ∃ η ∈ X.R 2 0, w460837 X 2 b η ≤ 1 ∧
    ∀ β' ∈ P, β'.2.val (M.red β'.1 (η * M.gen X β' ^ 2)) = if β' = β then 1 else 0

end

variable (L) in
def w767491 {r : ℕ} (ξ : Fin r → F →ₗ[Ω] Ω) (y : ℝ) : Prop := ∀ ε > 0, ∃ (S : w753444 L) (M : w289150 Ω F S) (P : Finset S.w931005),
  w740853 X b M P ∧ (2 * w236986 Ω F - 2) * drop (v386819 b (w717762 X b M P))
    (v386819 b (w717762 X b M P) ⊔ fun η => Finset.univ.sup fun a => b (ξ a η)) (X.R 2 0) + 3 * ∑ β ∈ P, M.v725453 β ≤ y + ε

def w101886 : Prop := w460624 fun L Ω F _ _ _ _ _ _ t C => ∀ (r : ℕ) (ξ : Fin r → F →ₗ[Ω] Ω) (d : Derivation ℤ Ω Ω)
  (a : Derivation ℤ F F), d t = 1 → (∀ c, d (algebraMap L Ω c) = 0) → w076961 d a →
  (∀ η ∈ C.X.R 2 0, (∀ i, ξ i η = 0) → w076561 C.X a η = 0) →
    ∀ φ : w267866 L t → ℝ, v114827 φ → (∀ b, w767491 L C.X b.1 ξ (φ b)) → C.w488808 ≤ v463997 φ

end w439130.w893729
