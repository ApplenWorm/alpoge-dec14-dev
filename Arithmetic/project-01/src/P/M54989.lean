import Mathlib
import P.M57542
import P.M03696

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w018216

open Polynomial

namespace C

theorem w788556 : w018216.v568754.w182288 := by
  intro L _ _ m w131897 w186381
  classical
  obtain ⟨⟨hfin, hcard⟩, w423081⟩ := w018216.w182288 w186381
  have w713276 : w131897 ≠ 0 := w186381.1.ne_zero
  have hlc : w131897.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 w713276
  refine ⟨w131897.leadingCoeff.roots.toFinset ∪ hfin.toFinset.image Prod.fst, ?_, ?_⟩
  · have h1 : w131897.leadingCoeff.roots.toFinset.card ≤ m :=
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
        ((C.w767609.mp le_rfl w131897.natDegree).trans w186381.2.2.1))
    have h2 : (hfin.toFinset.image Prod.fst).card ≤ 2 * m ^ 3 :=
      Finset.card_image_le.trans (by rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hcard)
    have := Finset.card_union_le w131897.leadingCoeff.roots.toFinset (hfin.toFinset.image Prod.fst)
    omega
  · intro x hx w217862
    rw [Finset.mem_union, not_or] at hx
    have w246520 : w131897.leadingCoeff.eval x ≠ 0 := fun h0 =>
      hx.1 (Multiset.mem_toFinset.2 ((mem_roots hlc).2 h0))
    have hno : ∀ y, (x, y) ∈ w195482 w131897 → (x, y) ∉ w195482 (derivative w131897) := fun y h1 h2 =>
      hx.2 (Finset.mem_image.2 ⟨(x, y), (Set.Finite.mem_toFinset hfin).2 ⟨h1, h2⟩, rfl⟩)
    have hfne : v892529 w131897 x ≠ 0 := C.w041573 w186381 x
    have w181343 : (↑(w715738 w131897 x) : Set L) = {y : L | (x, y) ∈ w195482 w131897} := by
      ext y
      rw [Finset.mem_coe]
      unfold w715738
      rw [Multiset.mem_toFinset, mem_roots hfne, IsRoot.def]
      unfold v892529
      rw [map_evalRingHom_eval]
      exact Iff.rfl
    rw [← Set.ncard_coe_finset, w181343]
    exact w423081 x w246520 w217862 hno

end C

end w018216
