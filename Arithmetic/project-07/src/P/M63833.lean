module
public import P.M12160

@[expose] public section

noncomputable section
namespace w439130.v262029.w374723.v074912
open MvPolynomial w439130.V.w618655 w439130.V.w618655.v074912

def w390203 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ),
  ∃ D : {i // i ∉ T} → Derivation ℤ (MvPolynomial ι ℤ) (MvPolynomial ι ℤ),
    ∀ k j : {i // i ∉ T}, D k (ρ j) = if k = j then (w981541 T ρ).det else 0

def w654823 : Prop := w945950 → w390203 → w058201 →
  w365717 → w377930 → w560482

end w439130.v262029.w374723.v074912
