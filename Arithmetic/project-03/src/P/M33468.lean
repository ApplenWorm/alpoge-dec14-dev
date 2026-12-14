module
public import P.M38405

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual
namespace w287580
open MeasureTheory
open scoped ENNReal

def w954320 : Prop := ∀ (J : Type) [Fintype J] (E : J → Type) [∀ j, Field (E j)] [∀ j, Algebra w687479 (E j)]
  (F : Type) [Field F] [Algebra w687479 F] (i : ∀ j, E j →ₐ[w687479] F) (R : ∀ j, Subalgebra w687479 (E j)) (C : Type)
  [CommRing C] [Algebra w687479 C], v754733 i → ∀ ρ : ∀ j, R j →ₐ[w687479] C,
    ∃ ρ' : Algebra.adjoin w687479 (⋃ j, i j '' (R j : Set (E j))) →ₐ[w687479] C,
      ∀ j (r : R j) (h : i j r ∈ Algebra.adjoin w687479 (⋃ j, i j '' (R j : Set (E j)))), ρ' ⟨i j r, h⟩ = ρ j r

def w337725 : Prop := ∀ (J : Type) [Fintype J] (g G : ℕ) (e : Fin G ≃ J × Fin g)
  (f : J → (Fin g → ℂ) → ℝ≥0∞), (∀ j, ∫⁻ w, f j w < ∞) →
    ∫⁻ z : Fin G → ℂ, ∏ j, f j (fun k => z (e.symm (j, k))) = ∏ j, ∫⁻ w, f j w

end w287580
end w439130.w611278.Dual
