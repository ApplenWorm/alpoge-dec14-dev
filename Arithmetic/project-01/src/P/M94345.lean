import P.M94511

noncomputable section
namespace w439130.w078010

theorem w223948 : w816170 := by
  intro F ι _ _ _ _ s V Φ C hC k k' hkk'
  obtain ⟨w557112, w159613⟩ := hC
  have hind : LinearIndependent F fun k i => C i k :=
    Matrix.linearIndependent_cols_of_det_ne_zero w557112
  have hout : k' ∉ {k'' : Fin s | k'' < k} := fun h => absurd hkk' (not_le.mpr h)
  exact (w159613 k).2 _ (w159613 k').1 (hind.notMem_span_image hout)

end w439130.w078010
