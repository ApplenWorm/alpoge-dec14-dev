import Mathlib
import P.M33870
import P.M00242
import P.M01772

namespace v648205

namespace w838313

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

noncomputable def w745677 (A : Finset {v : InfinitePlace K // v.IsReal}) (a : K)
    (Y : InfinitePlace K → ℝ) : ℂ :=
  (∏ v ∈ A, ((embedding_of_isReal v.2 a : ℝ) : ℂ)) *
    exp (-((Real.pi * ∑ v : InfinitePlace K, (v.mult : ℝ) * Y v * v a ^ 2 : ℝ) : ℂ))

noncomputable def w252402 (A : Finset {v : InfinitePlace K // v.IsReal}) (y : logSpace K) : ℂ :=
  ((∏ v ∈ A, Real.exp (w984611 y v.1 / 2) : ℝ) : ℂ)

end w838313

end v648205
