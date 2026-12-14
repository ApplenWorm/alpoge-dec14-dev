import Mathlib
import P.M33870
import P.M00242

namespace v648205

namespace w838313

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem w107647 (J : (Ideal (𝓞 K))⁰) (g : Ideal (𝓞 K) → ℂ) :
    ∑' I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹},
        g ((I : Ideal (𝓞 K)) * J) =
      ∑' P : {P : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ P ∧ (P : Ideal (𝓞 K)).IsPrincipal}, g P := by
  classical
  let e : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹} ≃
      {P : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ P ∧ (P : Ideal (𝓞 K)).IsPrincipal} :=
    (((Equiv.dvd J).subtypeEquiv
      (p := fun I : (Ideal (𝓞 K))⁰ ↦ ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹)
      (q := fun P : {P : (Ideal (𝓞 K))⁰ // J ∣ P} ↦ ((P.1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)).IsPrincipal)
      (fun I ↦ by
        show _ ↔ (((J * I : (Ideal (𝓞 K))⁰)) : Ideal (𝓞 K)).IsPrincipal
        rw [← ClassGroup.mk0_eq_one_iff (SetLike.coe_mem _), Subtype.coe_eta, _root_.map_mul]
        constructor
        · intro h
          rw [h, mul_inv_cancel]
        · intro h
          exact eq_inv_of_mul_eq_one_right h)).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (fun P : (Ideal (𝓞 K))⁰ ↦ J ∣ P)
        (fun P ↦ (P : Ideal (𝓞 K)).IsPrincipal))).trans
      (Equiv.subtypeEquivRight (fun P ↦ by rw [nonZeroDivisors_dvd_iff_dvd_coe]))
  rw [← e.tsum_eq (fun P ↦ g P)]
  congr 1
  funext I
  show g ((I : Ideal (𝓞 K)) * J) = g (((J * I.1 : (Ideal (𝓞 K))⁰)) : Ideal (𝓞 K))
  rw [Submonoid.coe_mul, mul_comm]

end w838313

end v648205
