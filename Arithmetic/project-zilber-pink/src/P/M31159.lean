import P.M42997
import P.M60053

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v285448
open w357961 w357961.w560388.w846893 MvPolynomial NumberField w949381
open w357961.w560388 (w689164 w850890)

namespace w777653
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {y : V → ι → v608917 p}

omit [Fintype ι] in
theorem w261734 (x : w689164 (w667447 ι V)) :
    x.eval (v753862 p dep N y) ≤ (w938566 p dep N y x).dualAnnihilator := by
  induction x with
  | atom a =>
    cases a <;> exact le_rfl
  | sup x x' hx hx' =>
    show x.eval (v753862 p dep N y) ⊔ x'.eval (v753862 p dep N y) ≤
      (w938566 p dep N y x ⊓ w938566 p dep N y x').dualAnnihilator
    exact sup_le (hx.trans (Submodule.dualAnnihilator_anti inf_le_left))
      (hx'.trans (Submodule.dualAnnihilator_anti inf_le_right))
  | inf x x' hx hx' =>
    show x.eval (v753862 p dep N y) ⊓ x'.eval (v753862 p dep N y) ≤
      (w938566 p dep N y x ⊔ w938566 p dep N y x').dualAnnihilator
    rw [Submodule.dualAnnihilator_sup_eq]
    exact inf_le_inf hx hx'

theorem w171752 (x : w689164 (w667447 ι V)) :
    (w938566 p dep N y x).map (w722469 p dep (w080701.w702044 p) N).subtype ≤
      w749805 p dep (w080701.w702044 p) N (x.eval (v753862 p dep N y)) := by
  have h := w742792.1 (w261734 (p := p) (dep := dep) (N := N) (y := y) x)
  refine le_trans ?_ h
  have e : (w938566 p dep N y x).dualAnnihilator =
      w181772 p dep (w080701.w702044 p) N ((w938566 p dep N y x).map (w722469 p dep (w080701.w702044 p) N).subtype) := by
    rw [w181772, Submodule.comap_map_eq_of_injective (w722469 p dep (w080701.w702044 p) N).injective_subtype]
  rw [e, w073237]
  exact le_inf le_rfl (Submodule.map_subtype_le _ _)

theorem w485895 (v : V) (θ : ℝ) :
    (w689164.atom (w667447.t v Finset.univ θ) : w689164 (w667447 ι V)).eval (v753862 p dep N y) =
      w181772 p dep (w080701.w702044 p) N (w084218 dep (w080701.w702044 p) (y v) (w502878 Finset.univ) (θ * N)) :=
  rfl

end w777653

open w777653 in
theorem w265611 : w777653 := by
  intro ι V _ _ p _ dep N y v θ x' F hF _ hG
  have hb : ∀ Q ∈ w240864 p dep (w080701.w702044 p) 1 (θ * N),
      F * Q ∈ w749805 p dep (w080701.w702044 p) N (x'.eval (v753862 p dep N y)) := by
    intro Q hQ
    obtain ⟨h, hA⟩ := hG Q hQ
    have hm := Submodule.mem_map_of_mem (f := (w722469 p dep (w080701.w702044 p) N).subtype) hA
    exact w171752 x' hm
  have key := w911132 (N := N) (b := x'.eval (v753862 p dep N y)) (θ := θ * N) hF hb
  rw [← w485895 (N := N) (y := y) v θ] at key
  rw [w957111]
  exact div_le_div_of_nonneg_right key (Nat.cast_nonneg _)

end w439130.w906888.v285448
