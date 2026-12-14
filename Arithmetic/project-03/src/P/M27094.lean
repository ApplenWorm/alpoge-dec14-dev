import P.M13683

namespace w439130.w611278.v651840
open AlgebraicGeometry NumberField w681870

def w532392 : Prop := ∀ g, ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K)
  (A : w864268 K), A.dim = g ∧ ∀ (L : Type) [Field L] [NumberField L] (a : K →+* L),
    ∃ (A' : w864268 L) (ψ : A.v777681 →+* A'.v777681) (𝒩 : w611878 A' (𝓞 L)),
      w765773 a (algebraMap K _) (algebraMap L _) ψ ∧ 𝒩.w119823

end w439130.w611278.v651840
