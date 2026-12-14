module
public import P.M53808

@[expose] public section

namespace w439130.w165611

theorem w493103 : w385454 := by
  intro F _ _ θ h
  exact (Field.primitive_element_iff_algHom_eq_of_eval' ℚ ℂ (fun _ => IsAlgClosed.splits _) θ).mpr
    fun σ τ hστ => h σ τ hστ

end w439130.w165611
