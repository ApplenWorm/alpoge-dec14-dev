import P.M19634
import P.M71893

namespace w439130.Flat
open w439130.w906888 w439130.w906888.v033979

def w315540 (n a : ℕ) : ℕ → ℕ := w009727 n (w223586 n) a

def w482458 : Prop := ∀ n a : ℕ, 0 < n → n ≤ a → w806389 (w397788 n) n a (w315540 n a)

theorem w628089 (flat : w343613) (slope : w175935) : w482458 := fun _ _ hn hna =>
  w949381.w391179.Over.w706725 flat hn hna (w316807 slope
    (hna.trans ((Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (by norm_num)))))

end w439130.Flat
