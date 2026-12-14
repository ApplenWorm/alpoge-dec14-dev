module
public import P.M22139

@[expose] public section

namespace w439130.V.w052580

open AlgebraicGeometry Topology

private lemma w104534 (k : Type) [Field k] (V : w596018 k) :
    JacobsonSpace V.X :=
  LocallyOfFiniteType.jacobsonSpace V.toBase

theorem w745965 : w360520 := by
  intro k _ V x U hx
  have := w104534 k V
  have hlc : IsLocallyClosed (closure ({x} : Set V.X) ∩ (U : Set V.X)) := by
    rw [Set.inter_comm]
    exact ⟨U, closure {x}, U.isOpen, isClosed_closure, rfl⟩
  obtain ⟨x', ⟨w005232, hU⟩, hx'⟩ := nonempty_inter_closedPoints
    (Z := closure ({x} : Set V.X) ∩ (U : Set V.X))
    ⟨x, subset_closure (Set.mem_singleton x), hx⟩ hlc
  exact ⟨x', hU, specializes_iff_mem_closure.mpr w005232, hx'⟩

end w439130.V.w052580
