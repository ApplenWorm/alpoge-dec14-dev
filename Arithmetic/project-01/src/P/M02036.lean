module
public import P.M45195
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

@[expose] public section

noncomputable section
namespace w439130.w611278.w561494.w905897
open Dual IsLocalRing
open scoped NNReal

variable {Φ : Type} [Field Φ]

def w915798 (w : Valuation Φ ℝ≥0) (x : Φ) : ResidueField w.valuationSubring :=
  if h : w x ≤ 1 then residue w.valuationSubring ⟨x, (Valuation.mem_valuationSubring_iff w x).2 h⟩ else 0

def w741080 (w : Valuation Φ ℝ≥0) (S : Set Φ) : Subfield (ResidueField w.valuationSubring) :=
  Subfield.closure (w915798 w '' {x ∈ S | w x ≤ 1})

def w235155 : Prop := ∀ (κ Λ : Type) [Field κ] [Field Λ] [IsAlgClosed Λ] (κ' : Subfield κ) (t : κ)
  (θ : κ →+* Λ) (s : Λ), Transcendental κ' t → Transcendental θ.fieldRange s →
    ∃ ι : κ →+* Λ, (∀ x ∈ κ', ι x = θ x) ∧ ι t = s

def w696388 : Prop := ∀ (E Φ : Type) [Field E] [Field Φ] (b : E →+* Φ) (w : Valuation Φ ℝ≥0) (g : ℕ)
  (t : Fin g → Φ), (∀ j, w (t j) ≤ 1) → ((letI := b.toAlgebra; w549286 (w.comap b) w t) ↔
    AlgebraicIndependent (w741080 w (Set.range b)) (w915798 w ∘ t))

def w814393 : Prop := ∀ (F Φ : Type) [Field F] [Field Φ] [Algebra w687479 F] [Algebra w687479 Φ]
  (c : F →ₐ[w687479] Φ) (s : w267866) (w : Valuation Φ ℝ≥0) (g : ℕ) (T : Fin g → F), w167902 s (w578634 w c) T →
    ∀ f, w (c f) ≤ 1 → IsAlgebraic (Subfield.closure (Set.range (w915798 w ∘ c ∘ T))) (w915798 w (c f))

def w028193 : Prop := w727714 → w599392 → ∀ (Φ : Type) [Field Φ] [Algebra w687479 Φ] (s : w267866)
  (w : Valuation Φ ℝ≥0), v767183 s w → ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra w687479 Ω) (_ : IsAlgClosed Ω)
    (w₀ : Valuation Ω ℝ≥0) (l : Φ →ₐ[w687479] Ω) (S : Ω), v767183 s w₀ ∧ w578634 w₀ l = w ∧
      IsAlgClosed (ResidueField w₀.valuationSubring) ∧ w204336 l w₀ ![S]

def w774348 : Prop := ∀ (κ : Type) [Field κ] (K : Subfield κ) (g : ℕ) (T U : Fin g → κ),
  AlgebraicIndependent K T → ¬AlgebraicIndependent K U → ∃ (κ' : Subfield κ) (i : Fin g), K ≤ κ' ∧
    Set.range U ⊆ κ' ∧ (∀ x, IsAlgebraic κ' x → x ∈ κ') ∧ Transcendental κ' (T i)

end w439130.w611278.w561494.w905897
