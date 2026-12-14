module
public import P.M96793
public import Mathlib.Computability.Partrec

@[expose] public section

namespace w387988.w607049

theorem w550411 (w513829 : w439130.V.w618655.w011933) {G : ℕ → ℕ} (hG : Computable G)
    (i : ℕ) : Computable (w439130.V.w618655.w126701^[i] G) := by
  induction i with
  | zero => exact hG
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact w513829 _ ih

theorem w480777 {G : ℕ → ℕ} (hG : Computable G) : Computable₂ (w439130.V.w618655.w300917 G) :=
  hG.comp Primrec.nat_add.to_comp

end w387988.w607049
