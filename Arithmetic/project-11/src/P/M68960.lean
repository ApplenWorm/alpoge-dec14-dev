import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

section

noncomputable section

namespace w403962.w525494

open NumberField

def w370835 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ℝ :=
  Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)|

def w781594 {F : Type} [Field F] [NumberField F] (I : Ideal (𝓞 F)) : ℝ :=
  ∑ P ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset, Real.log (Ideal.absNorm P : ℝ)

def w760411 {F : Type} [Field F] (X : F) : F := 4 * X / (1 + X) ^ 2

def w859182 (d : ℕ) : ℕ := 100 * (d + 1) ^ 3

def w316249 (d r : ℕ) : ℕ := 100 * (w859182 d + (d + 1) * r ^ 4)

end w403962.w525494
