import P.M92739
import P.M59825

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace w439130.w705092.Field
open w541206 w541206.v476208

theorem w234415 {O κ : Type} [CommRing O] [IsLocalRing O] [Field κ] {τ : O →+* κ}
    (hτ : Function.Surjective τ) (a : O) : τ a ≠ 0 ↔ IsUnit a := by
  rw [Ne, ← RingHom.mem_ker, IsLocalRing.ker_eq_maximalIdeal τ hτ, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    not_not]

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}

namespace v760493
variable (D : v760493 F K g)

instance v797816 : IsDiscreteValuationRing D.O := w857624 fun a => (D.mem a).1

instance v220271 : IsFractionRing D.O F := w549777 fun a => (D.mem a).1

theorem v176407 (a : D.O) : IsUnit a ↔ D.w a = 1 := by
  have ha := (D.mem a).1.1 a.2
  constructor
  · intro h
    obtain ⟨b, hb⟩ := h.exists_right_inv
    have h1 : D.w a * D.w b = 1 := by rw [← map_mul, ← Subring.coe_mul, hb, Subring.coe_one, map_one]
    have hb1 := (D.mem b).1.1 b.2
    nlinarith [apply_nonneg D.w (a : F), apply_nonneg D.w (b : F)]
  · intro h
    have h0 : (a : F) ≠ 0 := fun h0 => by simp [h0] at h
    exact IsUnit.of_mul_eq_one ⟨(a : F)⁻¹, (D.mem _).1.2 (by rw [map_inv₀, h, inv_one])⟩
      (Subtype.ext (mul_inv_cancel₀ h0))

def const : D.O →+* D.V :=
  ((algebraMap F K).comp D.O.subtype).codRestrict D.V fun a => (D.w509576 a).2 a.2

@[simp] theorem w860478 (a : D.O) : (D.const a : K) = algebraMap F K a := rfl

def τ : D.O →+* D.κ := D.w280025.choose

theorem w732058 : Function.Surjective D.τ := D.w280025.choose_spec.1

theorem w946489 (a : D.O) : algebraMap D.κ D.L (D.τ a) = D.ρ (D.const a) :=
  (D.w280025.choose_spec.2 a _ rfl).symm

end v760493

end w439130.w705092.Field
