import P.M95363
import P.M86607
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w851932
open Matrix Polynomial
open w692049 (w793557 w277309 Eqv w269440)
open w293723 (w686899)
open Top (w559729)
def w099182 : Prop := ∀ n, w399838.Y.w213904 (w399838.Y.w943200 n) (w399838.Y.v836415 3) w399838.Y.w943200 fun c => 0 < c ∧ ∀ (δ : w427199 n ℚ) (e N : ℕ), 0 < e → 0 < N → (minpoly ℚ δ).Separable → δ.det ≠ 0 →
  (∀ (l : ℕ) [Fact l.Prime], ¬ l ∣ N → ∃ g : w427199 n ℚ_[l], g ^ e = δ.map Rat.cast) → ∃ P : ℚ[X], aeval δ P ^ e = δ ^ c ∧ w068089 (w022064 δ) P
def w333899 : Prop := w969626 → w250404 → w562011 → w099182
def w076208 : Prop := ∀ (n r : ℕ) [Fact r.Prime], w399838.Y.w213904 ((w399838.Y.w943200 n).v873474 (w399838.Y.w943200 r)) (w399838.Y.v836415 2) w399838.Y.w943200 fun c => 0 < c ∧ ∀ (ζ : w427199 n ℚ_[r]) (e : ℕ), 0 < e → ζ ^ e = 1 → ζ ^ c = 1
end w581521.w851932
