import P.M62711
import P.M65684
set_option autoImplicit false

open w249175.P.w940399 in
theorem w249175.P.v475459 (he : w249175.v931748) : w249175.w678707 := fun _ _ _ _ x y =>
  have : Algebra.IsAlgebraic ℚ w249175.Q := AlgebraicClosure.isAlgebraic ℚ
  ⟨v585129 (h := @w249175.ht) he x, fun x' ⟨_, n, e⟩ => e ▸ w942729 (h := @w249175.ht) he x' n, w391106 (h := @w249175.ht) he x, w482155 (h := @w249175.ht) he x y, w544947 (h := @w249175.ht) he x,
    w582664 (h := @w249175.ht) he x y, w426023 (h := @w249175.ht) he x y, fun a => v642264 (h := @w249175.ht) he x fun p => a p.1 p.2⟩
