module
public import P.M72242

@[expose] public section

namespace w387988

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

theorem w013009 (σ : ℂ ≃+* ℂ) (p a : ℕ) (w : ℂ) :
    PowerSeries.map (σ : ℂ →+* ℂ) (w619015 p a w) = w619015 p a (σ w) := by
  ext N
  simp only [PowerSeries.coeff_map, w619015, PowerSeries.coeff_mk, map_add, map_sub, map_sum,
    map_mul, map_natCast, apply_ite (σ : ℂ →+* ℂ), map_pow, map_inv₀, map_div₀, map_one, map_ofNat,
    map_zero, RingHom.coe_coe]

end w387988
