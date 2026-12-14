module
public import P.M80466

@[expose] public section

namespace w439130.w611278.v160468

theorem w647362 : w086711 := by
  classical
  intro k Λ D _ _ _ _ S _ _ v w573381
  have w713276 : ∀ j, LinearMap.ker (Fintype.linearCombination k (v j)) ≠ ⊤ := by
    intro j htop
    obtain ⟨l, hl⟩ := Function.ne_iff.mp (w573381 j)
    have hmem : Pi.single l (1 : k) ∈ LinearMap.ker (Fintype.linearCombination k (v j)) :=
      htop ▸ Submodule.mem_top
    exact hl (by simpa [Fintype.linearCombination_apply_single] using hmem)
  obtain ⟨c, hc⟩ := Submodule.exists_forall_notMem_of_forall_ne_top _ w713276
  exact ⟨c, fun j => by simpa [Fintype.linearCombination_apply] using hc j⟩

end w439130.w611278.v160468
