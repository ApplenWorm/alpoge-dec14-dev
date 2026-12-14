import P.M96860
import P.M86607
import P.M23623
import P.M87017
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w851932
open Matrix Polynomial w063846
open w692049 (w793557 w277309 Eqv v080436 w269440)
open w306800 (w767388 w943200)
open w293723 (w686899)
open Top (w559729)
open w380013 (w871026 w036862)
variable (D : w063846)
variable {D}
section
variable {C : D.v410370} {p : ℕ} [Fact p.Prime] (e : w380013.w579524 D C p)
end
def w578774 : Prop := w380013.w786381 (w185926 := (w399838.Y.v836415 1)) (Sₜ := w399838.Y.w632472.top) fun e _ => ∀ M, ∀ a ∈ e.𝒜 M, ∀ (x : a.R →+* e.w.V) (f : Fin e.s.m → a.R),
  IsUnit (x (Matrix.of fun i j => a.d i (f j)).det) → (∀ j, x (f j) ∈ e.ι.range) → ∃ ξ : a.R →+* e.W, e.ι.comp ξ = x
def w966139 (S : w911996) : Prop := ∀ D, Top.w976102 D → w399838.Y.w213904 ((w399838.w814828.w859874 S D).v873474 (w399838.Y.w943200 D)) (w399838.Y.v836415 2) w399838.Y.w943200 fun (k : w559729) => FiniteDimensional ℚ k ∧ ∀ 𝔱 x δ₀, w871026 D 𝔱 x → v405171 D 𝔱 δ₀ → ∃ N, 0 < N ∧
  ∀ q (w : w793557 q) u, ¬ q ∣ N → One w (k ⊔ IntermediateField.adjoin ℚ (w022064 δ₀)) → (S.C D).w180751 w.σ x x u → ∃ ψ, w036862 D 𝔱 ψ ∧
    (∀ M, 0 < M → M.Coprime q → Eqv q M ψ (w277309 (u M))) ∧ ∀ (z : w295602 D.n ℂ) (k : ℤ) (a : ℂ), z ≠ 0 →
      ad D.L ℂ (Complex.I • v337716 x) *ᵥ z = (k : ℂ) • z → w933418.v083616 ψ *ᵥ z = a • z → w.ν a = w.ν q ^ k
def w329262 : Prop := w700457 → w973852 → w851079 → w101002 → w790826 → ∀ S, w380013.w790026 S → w966139 S
def w369073 : Prop := w234091.v132643 → w234091.w276988 → w700457 → w973852 → w851079 → w383877 → w101002 → w313396 → ∀ S, w966139 S → w380013.w998329 S
def w360704 : Prop := w851079 → w099182 → w076208 → w380013.w321245
variable (C : D.v410370) (l : ℕ) [Fact l.Prime]
end w581521.w851932
