module
public import P.M75410
public import P.M36651

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace w357961.w075803.w547866
open w913560
variable {R : w913560} {a b c : ℕ → ℕ}

variable {r : ℕ} {𝔭 𝔮 : v921748} {u v w : ℕ → ℕ}

theorem w831814 (w233979 : 𝔭.v364617 R) : ∀ᶠ i in (R.U : Filter ℕ), (𝔭.v490912 i : ℝ) ≤ 𝔭.u i := by
  refine w233979.1.mono fun i h2 => ?_
  rcases 𝔭 with u | u
  · simp [v921748.v490912, v921748.u, w220534]
  · have : (2 : ℝ) ≤ u i := by exact_mod_cast h2
    simp only [v921748.v490912, v921748.u, Pi.one_apply, Int.cast_one]
    linarith

variable (W : w370565 R a b c)

end w357961.w075803.w547866
