module
public import P.M25349
public import P.M45833

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace w464983
variable (F : w464983 ρ)

theorem w216953 {T : w424533 ρ} {R : Type} [CommRing R] [Algebra k R] {P : T.w300491 R}
    {c : Fin (F.r₁ + 1)} : (∃ z, F.w588642 T P c z) ↔ ∃ x, T.w588642 P (F.w667821 c) x ∧ IsUnit (aeval x (F.Φ c)) := by
  constructor
  · rintro ⟨z, hc, x, u, hx, hz⟩
    exact ⟨x, hx, IsUnit.of_mul_eq_one u (by rw [mul_comm, ← hz c, hc])⟩
  · rintro ⟨x, hx, hu⟩
    exact ⟨fun d => ↑hu.unit⁻¹ * aeval x (F.Φ d), hu.val_inv_mul, x, _, hx, fun d => rfl⟩

def group (hρ : v178736 ρ) (T : w424533 ρ) (hT : ∀ j, T.w449565 j) : w424533 F.v919740 where
  w300491 := T.w300491
  group := T.group
  map := T.map
  map_id := T.map_id
  map_map := T.map_map
  w449565 _ := True
  w588642 P c z := F.w588642 T P c z
  w400288 h := ⟨h.1, F.w875175 hρ h⟩
  w400542 _ := trivial
  w360555 _ hc hz := F.w360555 hT hc hz
  ext := by
    rintro R _ _ P Q c z ⟨hc, x, u, hx, hz⟩ ⟨-, y, v, hy, hz'⟩
    rw [F.w766599 hx hc hz] at hx
    rw [F.w766599 hy hc hz'] at hy
    exact T.ext hx hy
  w928753 := by
    rintro R _ _ P i j z y ⟨-, x, u, hx, hz⟩ ⟨hyi, x', v, hx', hy⟩
    have hxx := T.w928753 hx hx'
    have w573381 : v * aeval x' (F.Φ i) = 1 := by rw [← hy i, hyi]
    funext d
    rw [Pi.smul_apply, smul_eq_mul, hz d, hz i, hy d, hxx, w465852 (F.w736960 d),
      w465852 (F.w736960 i)]
    linear_combination (-(u * x (F.w667821 i) ^ F.D * aeval x' (F.Φ d))) * w573381
  smul := by
    rintro R _ _ P i j z w - ⟨-, x, u, hx, hz⟩ hw
    have w334834 : aeval x (F.Φ i) = x (F.w667821 i) * aeval x (F.w810337 i) := by rw [F.eq_mul, map_mul, aeval_X]
    have w573381 : (w * u * aeval x (F.w810337 i)) * x (F.w667821 i) = 1 := by rw [← hw, hz i, w334834]; ring
    have hP := T.smul (hT (F.w667821 i)) hx w573381
    have h1 : (x (F.w667821 i) * (w * u * aeval x (F.w810337 i))) ^ F.D = 1 := by rw [mul_comm, w573381, one_pow]
    refine ⟨by rw [Pi.smul_apply, smul_eq_mul, hw], _, w * u * x (F.w667821 i) ^ F.D, hP, fun d => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, hz d, w465852 (F.w736960 d)]
    linear_combination (-(w * u * aeval x (F.Φ d))) * h1
  w787525 := by
    rintro R S _ _ _ _ f P c z ⟨hc, x, u, hx, hz⟩
    refine ⟨by show f (z c) = 1; rw [hc, map_one], fun l => f (x l), f u, T.w787525 f hx, fun d => ?_⟩
    show f (z d) = _
    rw [hz d, map_mul, ← AlgHom.comp_apply, comp_aeval]
  cover := by
    intro L _ _ P
    obtain ⟨j, x, hx⟩ := T.cover P
    obtain ⟨hxj, w992962⟩ := T.w400288 hx
    obtain ⟨d, rfl, w713276⟩ := F.cover L j x hxj w992962
    exact ⟨d, fun e => (aeval x (F.Φ d))⁻¹ * aeval x (F.Φ e), inv_mul_cancel₀ w713276, x, _, hx, fun e => rfl⟩
  isOpen := by
    intro R _ _ P c
    obtain ⟨I, hI⟩ := T.w350923 P (F.w667821 c) (F.Φ c)
    exact ⟨I, fun S _ _ f => F.w216953.trans (hI S f)⟩

end w464983
end w387988.w430892
