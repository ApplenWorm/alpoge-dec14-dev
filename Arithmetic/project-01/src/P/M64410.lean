import P.M40825
import P.M67456
import P.M35075
import P.M45138
set_option autoImplicit false

theorem w249175.P.w918809 : w249175.w846485 := by
  intro K L _ _ N le w314287 h
  letI : Algebra K L := (IntermediateField.inclusion le).toAlgebra
  refine w249175.P.w399920.v044035 K L w314287 w733392.F.w115251.w493308 fun v c => w814108.v029659 (fun _ => rfl) v ?_
  rintro g ⟨E, a⟩
  refine h _ (AlgEquiv.ofRingEquiv (f := g.1) fun q => map_ratCast g.1 q) (fun m => c ?_) (fun x => g.2 x x.2) ⟨E.p, E.prime, E.e, E.above, fun z l => ?_⟩
  · have k : algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L) N ∈ v.asIdeal := m
    rwa [map_natCast] at k
  · have k := a z l
    rw [pow_one] at k
    exact k
