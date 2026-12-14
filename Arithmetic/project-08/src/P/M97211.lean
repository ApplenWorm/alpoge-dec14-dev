module
public import P.M25666

@[expose] public section

namespace w387988

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

noncomputable def w508455 (τ : ℍ) (μ : ℂ) (hμ : μ ≠ 0) : PeriodPair where
  ω₁ := μ
  ω₂ := μ * τ
  indep := by
    refine LinearIndependent.pair_iff.2 fun s t h => ?_
    have h' : s • (1 : ℂ) + t • (τ : ℂ) = 0 := by
      have hm : μ * (s • (1 : ℂ) + t • (τ : ℂ)) = 0 := by
        rw [← h]
        simp only [Complex.real_smul]
        ring
      exact (mul_eq_zero.1 hm).resolve_left hμ
    exact LinearIndependent.pair_iff.1 (w177084 τ).indep s t h'

end w387988
