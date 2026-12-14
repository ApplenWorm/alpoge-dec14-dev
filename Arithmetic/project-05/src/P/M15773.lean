module
public import P.M45999

@[expose] public section

noncomputable section
namespace w439130.w843312
open Module

def w685269 : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K], w106222 F K →
  ∀ t : K, Transcendental F t → ∀ a : F,
    {O ∈ w627467 F K | t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1}.encard ≤
      finrank (IntermediateField.adjoin F {t}) K

def w286582 : Prop := ∀ (K : Type) [Field K] (r : ℕ) (O : Fin r → ValuationSubring K),
  (∀ i j, i ≠ j → ¬ O i ≤ O j) → ∀ i, ∃ x : K, (O i).valuation (x - 1) < 1 ∧ ∀ j, j ≠ i → (O j).valuation x < 1

def w243127 : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K], w106222 F K →
  ∀ O O' : ValuationSubring K, O ∈ w627467 F K → O' ∈ w627467 F K → O ≤ O' → O = O'

def w600824 : Prop := w286582 → w243127 → w685269

end w439130.w843312
