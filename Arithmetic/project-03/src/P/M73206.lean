module
public import P.M18511

@[expose] public section

namespace w439130.w611278

theorem w313660 : w686035 := by
  intro g L K _ _ _ m c hc
  change ((algebraMap L m.ring c * m.coeff : m.ring) : K) • _ = algebraMap L K c • m.v489398
  rw [w219925.v489398, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, mul_smul]
  rfl

end w439130.w611278
