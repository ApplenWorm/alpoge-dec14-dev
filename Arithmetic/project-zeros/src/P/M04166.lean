module

public import P.M47320
public import P.M77714
public import P.M22184
public import P.M70259
public import P.M90571
public import P.M82739
public import P.M80102
public import P.M52537
public import P.M49552
public import P.M38730
public import P.M65019

@[expose] public section

namespace w920300.w296662
open w920300.w296662 w920300.w296662.w565755

theorem w224895 : w154204 fun S U lam m => ∃ ξ, w092834 S U lam m ξ := by
  intro p _ _ W _ D S U lam m hU hI ok
  have odd : p ≠ 2 := by have := S.w868376; omega
  have lines : w315844 fun X => Nonempty (w199645 X) := fun p _ m Ω κ X h =>
    w359515 w373451 w299048 w607613 p m Ω κ X h
      (w513083 w373451 p m Ω κ X h (w411098 p m Ω κ X h) (w258775 p m Ω κ X h))
  obtain ⟨ξ, hξ⟩ := w001472 w373451 w307039 lines p W D S U lam m hU hI ok
  have ex := S.exact hU hI ok (m + 1)
  exact ⟨ξ, hξ, w500112 w373451 p _ _ _ ξ _ m.succ_pos odd ex hξ.1
    (w185140 w299048 w607613 p _ _ _ ξ _ m.succ_pos odd ex hξ.1)⟩

end w920300.w296662
