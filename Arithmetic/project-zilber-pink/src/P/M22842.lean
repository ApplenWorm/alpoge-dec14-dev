import P.M73138
import P.M85547

set_option autoImplicit false
noncomputable section
namespace w399838.Z.w342249
open MvPolynomial w581521.Z
open w810138.F (w340002 w071643)
theorem w214596 (w109143 : w810138.F.w781405) (a2 : w810138.F.w410957) (f1 : w810138.F.w047994) (p1 : w810138.w250134.w047994) : w430536 := fun s κ _ η I R _ n pre a b C o g => by
  have c : (w340002 : Set ℂ).Countable := (Algebraic.countable ℚ ℂ).mono fun _ m => mem_algebraicClosure_iff.1 m
  have l : (2 * R ^ R + 1) * (R + 1) ^ 4 ≤ A 2 R := by
    have := w857491 (a := R) (b := R) (k := R) (by omega) (by omega)
    have := w857491 (a := R + 1) (b := R) (k := 2) (by omega) (by omega)
    refine le_trans ?_ (w857491 (a := A 1 R + 3) (b := A 1 R) (k := 4) le_rfl (by nlinarith))
    rw [show (R + 1) ^ 4 = ((R + 1) ^ 2) ^ 2 by ring, pow_add _ 2 2]
    exact Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left (by omega) 2)
  obtain ⟨a', b', u, v, w⟩ := @v343061 _ _ _ _ R n I _ ((f1 κ w340002 η).1 (IsAlgClosure.isAlgClosed ℚ (K := algebraicClosure ℚ ℂ))) _ c
    (fun _ h => h.1) (fun E e => (w109143 E e).2 s) (fun t i => ((a2 w340002 c.to_subtype).1 s _ _ pre.1.algebraicClosure i.algebraicClosure).elim
      fun τ h => ⟨τ ∘ η, w853200.2 fun Q e => (comp_aeval_apply η (⟨τ.toRingHom, fun z => h.1 _ z.2⟩ : ℂ →ₐ[w340002] ℂ) Q).symm.trans
        (by rw [e, map_zero]), funext h.2⟩)
    (fun j => (pre.2 j).imp fun Q q => ⟨fun z => q.2.2 (by rw [z, map_zero, map_zero]), (p1 _ Q _ _ q.1).1,
      fun m => by rw [coeff_map]; exact intCast_mem w340002 _, by
        rw [eval_map, eval₂_rename, ← q.2.1]
        exact congrArg (eval₂ _ · Q) (funext fun o => by cases o <;> rfl)⟩) a b C o g
  exact ⟨a', b', u.trans l, v.trans l, w⟩
end w399838.Z.w342249
