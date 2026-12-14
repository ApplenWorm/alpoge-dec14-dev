import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum

namespace w439130.v274497.w279831
open Polynomial

theorem w020811 {k F L : Type} [Field k] [Field F] [Algebra k F] [FiniteDimensional k F]
    [Field L] [Algebra k L] (x : F) (r : L)
    (hr : ((Algebra.lmul k F x).charpoly.map (algebraMap k L)).IsRoot r) :
    ((minpoly k x).map (algebraMap k L)).IsRoot r := by
  classical
  have : Nonempty (Fin (Module.finrank k F)) := ⟨⟨0, Module.finrank_pos⟩⟩
  set b := Module.finBasis k F
  set A := Algebra.leftMulMatrix b x with w948971
  have hA : aeval A (minpoly k x) = 0 := by
    rw [w948971, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  set w245618 := A.map (algebraMap k L) with w100893
  have w748681 : aeval w245618 ((minpoly k x).map (algebraMap k L)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap]
    have w428092 : w245618 = (Algebra.ofId k L).mapMatrix A := rfl
    rw [w428092, Polynomial.aeval_algHom_apply, hA, map_zero]
  have hch : (Algebra.lmul k F x).charpoly = A.charpoly := by
    rw [w948971, Algebra.leftMulMatrix_apply, LinearMap.charpoly_toMatrix]
  rw [hch, ← Matrix.charpoly_map] at hr
  have hspec : r ∈ spectrum L w245618 := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hr
  have hmem := spectrum.subset_polynomial_aeval w245618 ((minpoly k x).map (algebraMap k L)) ⟨r, hspec, rfl⟩
  rw [w748681, spectrum.zero_eq] at hmem
  exact Set.mem_singleton_iff.mp hmem

end w439130.v274497.w279831
