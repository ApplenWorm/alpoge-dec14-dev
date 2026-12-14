import P.M56032
import P.M36082

open MvPolynomial

namespace w439130.w772194

def w840785 : Prop := ∀ (k : Type) [Field k] [CharZero k] [Algebra k ℂ] (N : ℕ)
  (G : Set (MvPolynomial (Fin N) k)), (⊤ : IntermediateField ℚ k).FG → (∀ g ∈ G, ∃ e, g.IsHomogeneous e) →
  w450912 {y : v506607 N | y ≠ 0 ∧ ∀ g ∈ G, aeval y g = 0} →
  ∀ (F : Type) [Field F] [Algebra k F] [FiniteDimensional k F],
    {x : Projectivization F (Fin N → F) | ∀ g ∈ G, aeval x.rep g = 0}.Finite

def w394514 : Prop := ∀ (k : Type) [Field k] [CharZero k] [Algebra k ℂ] (N : ℕ)
  (G H : Set (MvPolynomial (Fin N) k)), (⊤ : IntermediateField ℚ k).FG → (∀ g ∈ G ∪ H, ∃ e, g.IsHomogeneous e) →
  w910908 {y : v506607 N | y ≠ 0 ∧ ∀ g ∈ G, aeval y g = 0} {y | ∀ h ∈ H, aeval y h = 0} →
  ∀ (F : Type) [Field F] [Algebra k F] [FiniteDimensional k F],
    {x : Projectivization F (Fin N → F) | (∀ g ∈ G, aeval x.rep g = 0) ∧ ∃ h ∈ H, aeval x.rep h ≠ 0}.Finite

def w273732 : Prop :=
  w733592.w563874 → v442897 → w197764 → w840785

def w763133 : Prop := w733592.w563874 → v442897 → w091438 → w394514

end w439130.w772194
