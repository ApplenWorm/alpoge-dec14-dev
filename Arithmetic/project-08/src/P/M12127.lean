module
public import P.M04603
public import P.M29282

@[expose] public section

namespace w439130.v262029.v131027

open Real UpperHalfPlane w387988

private theorem w880113 {p : ℕ} (hp : w336002 ≤ p) : 100 ≤ p := by
  have h := w890344.w529221 hp
  have h2 : (100 : ℝ) ≤ p := le_trans (by norm_num) h
  exact_mod_cast h2

theorem w443290 : w539337 := by
  intro hN hW p _ c τ hp hτ
  exact ⟨hN p c τ (w880113 hp) hτ,
    fun h => hW p c τ (w890344.w529221 hp) hτ h⟩

end w439130.v262029.v131027
