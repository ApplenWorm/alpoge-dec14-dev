import P.M58032

set_option autoImplicit false
noncomputable section
namespace w228282.LT.w605654
open Matrix Complex w810138

variable {g₁ r₁ g r : ℕ}

@[simp] theorem w350908 (i : Fin g₁) : w573246 g₁ r₁ g r (.inl (Fin.castAdd r₁ i)) = Fin.castAdd (r₁ + r) (Fin.castAdd g i) := by
  simp [w573246, Equiv.sumSumSumComm]
@[simp] theorem w713734 (j : Fin r₁) : w573246 g₁ r₁ g r (.inl (Fin.natAdd g₁ j)) = Fin.natAdd (g₁ + g) (Fin.castAdd r j) := by
  simp [w573246, Equiv.sumSumSumComm]
@[simp] theorem w983547 (i : Fin g) : w573246 g₁ r₁ g r (.inr (Fin.castAdd r i)) = Fin.castAdd (r₁ + r) (Fin.natAdd g₁ i) := by
  simp [w573246, Equiv.sumSumSumComm]
@[simp] theorem w489493 (j : Fin r) : w573246 g₁ r₁ g r (.inr (Fin.natAdd g j)) = Fin.natAdd (g₁ + g) (Fin.natAdd r₁ j) := by
  simp [w573246, Equiv.sumSumSumComm]

theorem w059633 (s : w300491 (g₁ + r₁)) (T : w300491 (g + r)) (a b) :
    w228578 s T (w573246 g₁ r₁ g r a) (w573246 g₁ r₁ g r b) = fromBlocks s 0 0 T a b := by
  simp [w228578, reindex_apply]

end w228282.LT.w605654
