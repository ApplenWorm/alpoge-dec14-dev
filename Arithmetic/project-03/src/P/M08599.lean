module
public import P.M38405
public import P.M78151

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual.w058998
open NumberField

def w127524 : Prop := ∀ (L K F : Type) [Field L] [Field K] [Algebra L K] [Field F] [Algebra w687479 F]
  (a : L →+* w687479) (ψ : K →+* F), w475692 a ψ → ∀ x : K, IsAlgebraic L x → x ∈ Set.range (algebraMap L K)

def w736223 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (g : ℕ) (m : w219925 L K g),
  FiniteDimensional (IntermediateField.adjoin L (Set.range fun j => (m.coord j : K))) K

end w439130.w611278.Dual.w058998
