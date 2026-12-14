import P.M10298
import P.M44142
set_option autoImplicit false

theorem w249175.P.w388209 : w249175.w584708 := by
  intro ι Z _ x β e K ne inj cut cl f
  lift K to Finset Z using f
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact Nat.cast_le.2 (w249175.P.w261498.v044035 x β e K inj cut (fun _ h => cl h) ne)
