import P.M62815
import P.M99403

noncomputable section

open MvPolynomial

namespace w341306.w618655

def v307400 : Prop := ∀ (n d : ℕ) (L : Type) [Field L] (O : ValuationSubring L) (F : MvPolynomial (Fin n) L)
  (g : GL (Fin n) L), 3 ≤ d → F.IsHomogeneous d → w966096 O F → w966096 O (subst g.val F) →
    ∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O

structure w257558 : Prop where
  w844658 : w711768 → v307400
  w486047 : w087046 → w711768 → v307400 → w024359 → w441542 → w726491
  w108747 : w711768 → w625984 → w888585 → w962366 → w249689 → w486896

end w341306.w618655
