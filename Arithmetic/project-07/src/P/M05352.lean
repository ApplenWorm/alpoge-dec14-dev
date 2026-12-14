module
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

namespace w387988


theorem w037739 {K : Type} [NontriviallyNormedField K] [CompleteSpace K]
    [IsUltrametricDist K] {w273112 : K ≃+* K} (hiso : ∀ x, ‖w273112 x‖ = ‖x‖)
    (σ' : AlgebraicClosure K ≃+* AlgebraicClosure K)
    (hσ' : ∀ x, σ' (algebraMap K (AlgebraicClosure K) x) = algebraMap K (AlgebraicClosure K) (w273112 x))
    (z : AlgebraicClosure K) :
    spectralNorm K (AlgebraicClosure K) (σ' z) = spectralNorm K (AlgebraicClosure K) z := by
  have hcomp : (algebraMap K (AlgebraicClosure K)).comp (w273112 : K →+* K) =
      (σ' : AlgebraicClosure K →+* AlgebraicClosure K).comp (algebraMap K (AlgebraicClosure K)) := by
    ext x
    exact (hσ' x).symm
  have w159613 := minpoly.map_eq_of_equiv_equiv hcomp z
  unfold spectralNorm
  rw [← w159613]
  unfold spectralValue
  congr 1
  funext n
  have w795580 : (Polynomial.map (w273112 : K →+* K) (minpoly K z)).natDegree = (minpoly K z).natDegree :=
    Polynomial.natDegree_map_eq_of_injective (f := (w273112 : K →+* K)) w273112.injective _
  simp only [spectralValueTerms, w795580, Polynomial.coeff_map, RingEquiv.coe_toRingHom, hiso]

end w387988
