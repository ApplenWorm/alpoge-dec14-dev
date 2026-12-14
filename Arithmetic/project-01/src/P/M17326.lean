import P.M34931

set_option autoImplicit false

noncomputable section
namespace w901613
open IntermediateField w955610 E291425

def w262917 : Prop := ∀ (Ω B : Type) [Field Ω] [Algebra w687479 Ω] [Fintype B] (n : ℕ) (D : Fin n → Derivation w687479 Ω Ω)
  (y : Fin n → Ω) (u : B → Fin n → Ω), (∀ a b, D a (y b) = if a = b then 1 else 0) → (∀ β, w527511 D (u β) ≠ 0) →
  (∀ β i, IsAlgebraic (adjoin w687479 (Set.range y)) (u β i)) → ∀ ε : ℝ, 0 < ε →
    (∀ β, w527511 D (u β) ∈ Subfield.closure (Set.range (w972091 y u))) ∧
    ∃ G : Finset Ω, (∀ g ∈ G, g ∈ Subfield.closure (Set.range (w972091 y u))) ∧ ∃ C : ℕ, ∀ (F : Type) [Field F]
      [NumberField F] (z : w439130.V.v294081 Ω F), (∀ g ∈ G, g ∈ z.A) → ∀ a b,
        w473002 (fun w => Real.log (w225675 w)) (fun β => z.val (w527511 D (u β))) (fun β i => z.val (u β i)) a b ≤
          ε * Height.logHeight (fun o => z.val (w972091 y u o)) +
            C * (Module.finrank ℚ F : ℝ) ^ (C + 1) * (1 + Real.log |(NumberField.discr F : ℝ)|)

end w901613
