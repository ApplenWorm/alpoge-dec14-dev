module
public import P.M88671
public import P.M70103

@[expose] public section

namespace w387988.w623502

open IntermediateField

theorem w784890 : w709595 := by
  intro k K _ _ _ _ t ht _
  obtain ⟨δ, -, hD⟩ := w387988.w897473.w861345.v816798.w021187 k K t ht
  intro ω
  have hω : ω ∈ Submodule.span K (Set.range (KaehlerDifferential.D k K)) := by
    rw [KaehlerDifferential.span_range_derivation]
    exact Submodule.mem_top
  have hle : Submodule.span K (Set.range (KaehlerDifferential.D k K)) ≤
      K ∙ KaehlerDifferential.D k K t := by
    rw [Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    rw [hD u]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  exact Submodule.mem_span_singleton.mp (hle hω)

end w387988.w623502
