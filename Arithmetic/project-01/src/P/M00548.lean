module
public import P.M33885

@[expose] public section

namespace w439130.w611278

theorem w654403 : w947692 := by
  intro M L _ i ζ hζ x hx
  have hle : w101956 M ≤ i.fieldRange :=
    Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_fieldRange.mpr ⟨ζ, hζ⟩))
  obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.mp (hle hx)
  exact ⟨y, hy⟩

end w439130.w611278
