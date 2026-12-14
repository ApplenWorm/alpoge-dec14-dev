import P.M18246
import P.M81357
import P.M72294
import P.M70542
import P.M20525

set_option autoImplicit false
noncomputable section
namespace w399838.w814828
open Matrix w581521 w581521.w380013 w399838.w693945
open w581521.w380013.B (U)
def w056201 : Prop := ∀ R (a : ℂ), w524132 R → w123946 R a → ∃ c ≤ A 9 R, w236842 (w556393.w570399.w735070 (a := a)) c
def w430536 : Prop := ∀ R (a : ℂ), w524132 R → w123946 R a → ∃ c ≤ A 9 R, w236842 (B.w005984 (a := a)) c
def w781503 : Prop := ∀ R (a b : ℂ), w524132 R → w123946 R a → w123946 R b → ∃ z : ℂ, w123946 (A 9 R) z ∧ ∀ σ : ℂ ≃+* ℂ, σ z = z → σ a = a ∧ σ b = b
def w890625 : Prop := ∀ R (a : ℂ), w123946 R a → ∀ σ : ℂ ≃+* ℂ, w851932.v050344 (.adjoin ℚ {a}) (σ ^ R.factorial)
def w843061 : Prop := ∀ R n (P : w427199 n ℂ), w524132 R → n ≤ R → (∀ i j, w123946 R (P i j)) → w123946 (A 9 R) P.det⁻¹ ∧ ∀ i j, w123946 (A 9 R) (P⁻¹ i j)

end w399838.w814828
