module
public import P.M26287

@[expose] public section

open Polynomial

namespace w439130.w966260.w451509

theorem w366902 : w411899 := by
  intro K L _ _ _ _ _ θ hθ y
  have hint : IsIntegral K θ := Algebra.IsIntegral.isIntegral θ
  have hadj : Algebra.adjoin K {θ} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, hθ]
    exact IntermediateField.top_toSubalgebra
  set pb := PowerBasis.ofAdjoinEqTop hint hadj
  have hgen : pb.gen = θ := PowerBasis.ofAdjoinEqTop_gen hint hadj
  have hdim : pb.dim = Module.finrank K L := pb.finrank.symm
  have hd : aeval θ (derivative (minpoly K θ)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable K θ).aeval_derivative_ne_zero (minpoly.aeval K θ)
  set z := aeval θ (derivative (minpoly K θ)) * y with hz
  have w430188 : ∀ i : Fin pb.dim, pb.basis.repr z i =
      Algebra.trace K L (y * (minpolyDiv K θ).coeff i) := by
    intro i
    have h := Module.Basis.traceDual_repr_apply pb.basis.traceDual z i
    rw [Module.Basis.traceDual_traceDual] at h
    rw [h, Algebra.traceForm_apply, Module.Basis.traceDual_powerBasis_eq, hgen, hz]
    congr 1
    field_simp
  have key := pb.basis.sum_repr z
  rw [← key, ← hdim, ← Fin.sum_univ_eq_sum_range
    (fun i => algebraMap K L (Algebra.trace K L (y * (minpolyDiv K θ).coeff i)) * θ ^ i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [w430188, Algebra.smul_def, PowerBasis.coe_basis, hgen]

end w439130.w966260.w451509
