import P.M65533
import P.M94744

set_option autoImplicit false
namespace w581521.w240050.w576032

theorem v381367 (h : w964983.v715206.w570820) : w175482 := fun D M k M0 w654583 w450000 => by
  obtain ⟨r, θ, 𝒯, ⟨a, b, _, ⟨j, rfl⟩, c, d⟩, e⟩ := h D M k M0 w654583 w450000
  exact ⟨j, r, θ, ⟨𝒯, e, a⟩, c, fun i => mul_one (k * j) ▸ (d 1 _).2 ⟨_, MvPolynomial.isHomogeneous_X ℂ i, fun _ _ =>
    (MvPolynomial.eval_X i).symm⟩, b, fun j f => (d j f).1⟩

end w581521.w240050.w576032
