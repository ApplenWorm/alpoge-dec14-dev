module

public import P.M93135

@[expose] public section

namespace w439130.w250134.w618655
open Polynomial

private theorem w376243 {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]
    (ν : (WittVector p K)[X]) (y : WittVector p K) :
    (ν.eval y).coeff 0 = ν.eval₂ WittVector.constantCoeff (y.coeff 0) := by
  change WittVector.constantCoeff (ν.eval₂ (RingHom.id _) y) = _
  rw [hom_eval₂, RingHom.comp_id]
  rfl

theorem w842219 : w927302 := by
  intro p _ K _ _ _ ν a hlead w432456 w585416
  have hc : IsUnit ν.leadingCoeff := WittVector.isUnit_of_coeff_zero_ne_zero _ hlead
  set f := C (↑hc.unit⁻¹ : WittVector p K) * ν with hf
  have hmonic : f.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one (by simp)
  have ht : (WittVector.teichmuller p a).coeff 0 = a := WittVector.teichmuller_coeff_zero p a
  have h₁ : f.eval (WittVector.teichmuller p a) ∈ Ideal.span {(p : WittVector p K)} := by
    rw [WittVector.mem_span_p_iff_coeff_zero_eq_zero, w376243, ht, hf, eval₂_mul,
      eval₂_C, w432456, mul_zero]
  have h₂ : IsUnit (Ideal.Quotient.mk (Ideal.span {(p : WittVector p K)})
      ((derivative f).eval (WittVector.teichmuller p a))) := by
    refine IsUnit.map _ ?_
    rw [hf, derivative_C_mul, eval_mul, eval_C]
    refine (Units.isUnit _).mul (WittVector.isUnit_of_coeff_zero_ne_zero _ ?_)
    rwa [w376243, ht]
  obtain ⟨y, hy, hya⟩ := HenselianRing.is_henselian f hmonic _ h₁ h₂
  refine ⟨y, ?_, ?_⟩
  · rw [IsRoot.def, hf, eval_mul, eval_C] at hy
    exact (Units.mul_right_eq_zero _).1 hy
  · have := (WittVector.mem_span_p_iff_coeff_zero_eq_zero _).1 hya
    change WittVector.constantCoeff (y - _) = 0 at this
    rw [map_sub, sub_eq_zero] at this
    exact this.trans ht

end w439130.w250134.w618655
