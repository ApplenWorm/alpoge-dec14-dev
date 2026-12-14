module
public import P.M69832

@[expose] public section

noncomputable section
namespace w439130.w611278.w808686
open MvPolynomial w439130.V.w618655 w439130.w364882 w439130.v587466 Fintype
open scoped Nat

variable {g M : ℕ}
def w874278 (g M : ℕ) : Option (w935068 g M ⊕ Frame g M ⊕ (Fin g → w935068 g M)) → w951984 g :=
  fun o => algebraMap (w034115 g) (w951984 g)
    (o.elim (algebraMap ℂ (w034115 g) (w794249 M)) (Sum.elim (w252331 M) (Sum.elim (w725268 M) (w829896 M))))

def w794764 (g M : ℕ) : Option (w935068 g M ⊕ Frame g M ⊕ (Fin g → w935068 g M)) → ℕ :=
  fun o => o.elim 0 (Sum.elim (fun _ => 1) (Sum.elim (fun _ => w277345 g) fun _ => g + 2))

abbrev w181654 (g M : ℕ) : Subalgebra ℚ (w951984 g) := Algebra.adjoin ℚ (Set.range (w874278 g M))

abbrev w868461 (g M : ℕ) : Subfield (w951984 g) := Subfield.closure (Set.range (w874278 g M))

end w439130.w611278.w808686
