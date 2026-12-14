import P.M06266
import P.M55320
import P.M25263

set_option autoImplicit false
noncomputable section
namespace w399838.X
open w581521
variable (F : ℕ → ℕ) (S : w911996)
def w411425 := w741866 F v683949.w138125
def w930344 : Prop := ∀ D n R, w424436.v782114 R D → D.n ≤ n → n ≤ R → v683949.w930344 S D n (F R)
def w094902 := w497402 F (v683949.w692142 S)
def w380182 : Prop := ∀ D R, w224615 D R → Top.w976102 D → w926680.v782114 D → w424436.v782114 (F R) D
def w894110 : Prop := ∀ D R (r₀ : ℕ) [Fact r₀.Prime], w224615 D R → Top.w976102 D → 2 < r₀ → r₀ ≤ R → w814828.v426013 S D (F R) r₀
end w399838.X
