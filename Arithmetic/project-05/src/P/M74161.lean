module

public import P.M76592
public import P.M51586
import P.M55004

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784
variable {r : w879198 (w142571 w656522) (w142571 w656522)}

open w807322 in
theorem w946967 (h : w333854 r) {ρ : w256928 r} (m : w899978 ρ) {I I' : Finset w656522} (hd : Disjoint I I')
    (w : w778730 r I I') {ι κ : Type} [Fintype ι] [Fintype κ] (S : m.W.N.Sub ι) (T : m.W.N.Sub κ)
    (hS : v776857 (w127576 w142571.v887503 m.F I) ι S) (hT : v776857 (w127576 w142571.v887503 m.F I') κ T) :
    w322504.w553964 (M := m.W.N) (S.w668941 T) = w322504.w553964 S * w322504.w553964 T := by
  obtain ⟨ρ'⟩ := w.r.w273739
  obtain ⟨W⟩ : Nonempty (w875043 ρ' (w.A.pc w142571.v665726, w.B.pc w142571.v665726) (w.A.pr w142571.v665726, w.B.pr w142571.v665726)) :=
    w180387 _ _ _ le_sup_right (by rw [ρ'.M.w899563, ρ'.w955926]; exact ENNReal.ofReal_ne_top)
  have L := v796793 ρ ρ'
  obtain ⟨S', w459056, _, _, U, hU, w427920⟩ := w895305 W m h hS
  obtain ⟨T', eT, _, _, U', hU', w298886⟩ := w050058 W m h hT
  exact (L.w825228 (L.w668941 w459056 eT)).trans ((w425310 W hU hU' w427920 w298886).trans
    (congrArg₂ (· * ·) (L.w825228 w459056).symm (L.w825228 eT).symm))

theorem w903551 (h : w333854 r) {ρ : w256928 r} (m : w899978 ρ)
    (w : ∀ I I', Disjoint I I' → Nonempty (w778730 r I I')) : w313321 w142571.v887503 m.F :=
  fun I I' hd _ _ _ _ S T hS hT => (w I I' hd).elim fun w =>
    w081954 _ _ (fun S T hS hT => w946967 h m hd w S T hS hT) S T hS hT

end w357961.v174784
