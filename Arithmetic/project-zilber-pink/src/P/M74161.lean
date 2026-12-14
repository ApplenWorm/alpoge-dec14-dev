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
theorem w946967 (h : w333854 r) {ρ : w256928 r} (m : w899978 ρ) {I I' : Finset w656522}
    (hd : Disjoint I I') (w : w778730 r I I') {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : m.W.N.Sub ι) (T : m.W.N.Sub κ)
    (hS : v776857 (w127576 w142571.v887503 m.F I) ι S) (hT : v776857 (w127576 w142571.v887503 m.F I') κ T) :
    w322504.w553964 (M := m.W.N) (S.w668941 T) = w322504.w553964 S * w322504.w553964 T := by
  obtain ⟨ρ'⟩ := w141786.w273739 w.r
  have L := v796793 (w := w) ρ ρ'
  have hfin (a b) : ρ'.M.rel (ρ'.U a ⊔ ρ'.K b) (ρ'.K b) ≠ ⊤ := by
    have := ρ'.M.rel_map 1 (ρ'.U a) (ρ'.K b); simp_all [w256928.w955926]
  obtain ⟨W⟩ := w180387 _ _ _ L.le' (hfin _ _)
  obtain ⟨S', w962639, _, _, U, hU, hS'⟩ := w895305 W m h hS
  obtain ⟨T', w414016, _, _, U', hU', hT'⟩ := w050058 W m h hT
  rw [L.w825228 (L.w668941 w962639 w414016), L.w825228 w962639, L.w825228 w414016, w425310 W hU hU' hS' hT']

theorem w903551 (h : w333854 r) {ρ : w256928 r} (m : w899978 ρ)
    (w : ∀ I I', Disjoint I I' → Nonempty (w778730 r I I')) : w313321 w142571.v887503 m.F :=
  fun I I' hd => w081954 _ _ (w946967 h m hd (w I I' hd).some)

end w357961.v174784
