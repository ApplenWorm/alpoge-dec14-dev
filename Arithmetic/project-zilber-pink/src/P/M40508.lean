import P.M83538
import P.M86607
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013
open Matrix
open Lie (v298013)
def w824948 : Prop := ∀ n l (H : w692049.w555103 n l), w476069.Std H → w399838.Y.w213904 ((w399838.Y.w943200 n).v873474 ((w399838.Y.w943200 l).v873474 (w399838.Y.w943200 H))) (w399838.Y.v836415 1) w399838.Y.w943200 fun (N : ℕ) => 0 < N ∧ (∀ g : w427199 n ℂ, v298013 H.L g → g ^ N ∈ w476069.G H ⊤ ⊤ ∧
  ∀ k ∈ w476069.G H ⊤ (⊤ : Subring ℂ), g * k * g⁻¹ ∈ w476069.G H ⊤ ⊤) ∧
  ∃ cl : w427199 n ℂ → Fin N, ∀ g g', v298013 H.L g → v298013 H.L g' → cl g = cl g' → g * g'⁻¹ ∈ w476069.G H ⊤ ⊤
def w205585 : Prop := ∀ n (L : w148367 n), (w825663 L ℚ).det ≠ 0 → w399838.Y.w213904 ((w399838.Y.w943200 n).v873474 (w399838.Y.w943200 L)) (w399838.Y.v836415 1) w399838.Y.w943200 fun (c : ℕ) => 0 < c ∧ ∀ (K : Type) [Field K] [CharZero K] (h : w295602 n K) (z : K),
  z ≠ 0 → (∃ s : Finset ℤ, Polynomial.aeval (ad L K h) (∏ i ∈ s, (Polynomial.X - Polynomial.C i : Polynomial ℤ)) = 0) →
  ∃ τ ∈ Submonoid.closure {u | ∃ x, IsNilpotent (ad L K x) ∧ u = IsNilpotent.exp (ad L K x)},
    ∀ (x : w295602 n K) (i : ℤ), ad L K h *ᵥ x = (i : K) • x → τ *ᵥ x = z ^ (c * i) • x
end w581521.w380013
