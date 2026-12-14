import P.M63038
import P.M13486
set_option autoImplicit false
namespace w258468.w186993.S
open MvPolynomial
theorem w613083 (iso : w258468.S.w007594) : w258468.S.w665212 := by
  intro k _ _ _ L _ _ N δ X ξ ⟨T, w277076, w417174⟩ h top c l σ _ a b w w015032 w271599 ind n
  subst w417174
  have H := v044035 (c := c + 1) (B := (c + 1 + 1) ^ Fintype.card (Fin N)) (T := T) (ξ := ξ) (fun Ω _ _ _ T' d => iso Ω (Fin N) (c + 1) T' d)
    (fun A m => (w277076 A m).trans (Nat.le_succ_of_le l)) h top (Nat.le_add_left 1 c) (w := w) (fun i => by
      by_cases z : aeval ξ b = 0
      · exact ⟨0, 1, by simp, by simp, by simp, by simp [w, z]⟩
      · exact ⟨a i, b, (w015032 i).trans c.le_succ, w271599.trans c.le_succ, z, rfl⟩) ind n
  rw [Fintype.card_fin] at H
  exact H
end w258468.w186993.S
