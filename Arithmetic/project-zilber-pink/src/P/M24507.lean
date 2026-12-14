import P.M90806
import P.M80517
import P.M57310

set_option autoImplicit false
namespace w399838.J
open w581521 Matrix w581521.L w581521.LT w581521.LT.A
variable {F : Sc}
theorem w962369 (g : w265480 F) (sl : w424436.w243879 F) (w384715 : w424436.w356848 F) : X.w380182 (w733626 F) := fun D R s w302158 ⟨_, _, _, _, _, _, _, _, dt⟩ => by
  obtain ⟨E, sd, -, ⟨m, r, A, U, P, cm, ⟨s1, s2⟩, ty⟩, -, sp⟩ := (sl D _ (w099830 g s 97) w302158).2.2.1
  obtain ⟨⟨w253539, w233073⟩, w774495, -⟩ := dt.cut.w996675
  have : Nonempty (Fin D.n) := not_isEmpty_iff.1 fun _ => w253539 (Subsingleton.elim _ _)
  obtain ⟨j, u⟩ := not_forall.1 (mt iSup_eq_bot.2 (s1.trans_ne top_ne_bot))
  have hU : U j = ⊤ := (w233073 _ fun x y b => (show ⊤ ≤ (U j).comap (-(ad D.L ℚ y).mulVecLin) from s1.ge.trans (iSup_le fun i x a => by
    show -(ad D.L ℚ y *ᵥ x) ∈ U j
    by_cases e : i = j
    · subst e
      obtain ⟨φ, f⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
      have := w395428.1 ((P i).gen.1.1 _ (Submodule.subset_span ⟨y, b, rfl⟩) _ (Submodule.subset_span ⟨x, a, rfl⟩)) φ
      exact neg_mem (Eq.mp (congrArg (· ∈ U i) ((congrArg (φ ∘ ·) (w894268 y x).symm).trans (funext fun k => LinearMap.congr_fun f _))) this)
    · rw [w860166.1 (s2 i j e a) y b, neg_zero]; exact zero_mem _)) trivial |> Eq.mpr (congrArg (· ∈ U j) (w605519 x y))).resolve_left u
  replace sp := sp j
  obtain ⟨w338389, w419095, r2, -⟩ := ty j
  dsimp only at sp
  generalize P j = P at sp w338389
  generalize U j = U at hU P sp w338389
  subst hU
  obtain ⟨y, t, m, ρ, ψ, a, z, e, d, -⟩ := w384715 D _ ⟨w253539, w233073⟩ w774495 ⟨sd, _, mem_connectedComponentIn D.mem, E, _, _, P, cm, w338389, w419095, r2, sp⟩
  exact w349855 F R ▸ ⟨y, t, m, ρ, ψ, a, z, e, d⟩
end w399838.J
