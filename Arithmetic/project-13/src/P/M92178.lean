import P.M96749

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

namespace w113662

variable (A : v166225)

theorem w090953 (y : A.A₀.M.F) (a : ℝ) : (A.B.w236950 y).step a = A.B.ext (y.step a) := rfl

theorem w162958 {y : A.A₀.M.F} (hy : A.A₀.w152852 y) : A.w152852 (A.B.w236950 y) := by
  refine ⟨(hy.1.image A.B.ext).subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨y.step a, ⟨a, rfl⟩, rfl⟩
  · rw [w090953]
    exact A.B.w376335 _ (hy.2 a)

theorem w753149 {y : A.A₀.M.F} {R : ℕ} (h : w904492.w327685 y R) : w904492.w327685 (A.B.w236950 y) R :=
  ⟨fun a => congrArg A.B.ext (h.1 a), (congrArg A.B.ext h.2.1).trans A.B.ext_top,
    (congrArg A.B.ext h.2.2).trans (w560912.w309117 A.B.ext A.B.w258405)⟩

theorem w407269 {y : A.A₀.M.F} (hy : A.A₀.w152852 y) : A.D (A.B.w236950 y) = A.d₀.D y := by
  simp only [v166225.D, v622112.D, v166225.v957260, w090953]
  congr 1
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun a =>
      A.dg.w625635 _ (hy.2 a))

end w113662

theorem w750285 : w113662 := fun A _ _ hy h =>
  ⟨w113662.w162958 A hy, w113662.w753149 A h, (w113662.w407269 A hy).le⟩

end w439130.w906888.v602443
