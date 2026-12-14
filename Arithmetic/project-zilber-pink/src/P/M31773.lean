import P.M19799
import P.M86607
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w476069
open Matrix IsLocalRing
open w692049 (w555103 w962158 Eqv w343542)
open Lie (v298013 w059037)
variable {n l : ℕ} (H : w555103 n l) {R : Type} [CommRing R]
variable (Λ : v574918 l) (A : Subring R)
def w461842 (w185926 : ℕ) (Sₜ : w399838.Y.w632472) (P : ∀ {n l : ℕ}, w555103 n l → ℕ → v574918 l → Prop) : Prop := ∀ n l (H : w555103 n l), Std H → w399838.Y.w213904 ((w399838.Y.w943200 n).v873474 ((w399838.Y.w943200 l).v873474 ((w399838.Y.w943200 H).v873474 (Sₜ)))) w185926 w399838.Y.w943200 fun c => 0 < c ∧ ∀ Λ, P H c Λ
theorem w461842.up {w405377 w185926 w324884 : ℕ} {Sₜ w622147 : w399838.Y.w632472} {P} (w689790 : w461842 (w185926 := w405377) (Sₜ := w622147) P) [w602661 : w399838.Y.w488775 Sₜ w622147 w324884]
    [w399838.Y.Le (Nat.add w405377 w324884) w185926] : w461842 (w185926 := w185926) (Sₜ := Sₜ) P := @fun x0 x1 w838305 w862646 => (@w689790 x0 x1 w838305 w862646).lift w602661
def w537828 : Prop := w461842 (w185926 := (w399838.Y.v836415 1)) (Sₜ := w399838.Y.w632472.top) fun H c Λ => ∀ (R : Type) [CommRing R] (A : Subring R), v364617 c A → H.K A = G H ⊤ A ∧
  (∀ g ∈ G H Λ A, v298013 H.L g ∧ (∀ i j, g i j ∈ A) ∧ ∃ g' ∈ G H Λ A, g * g' = 1) ∧ ∀ i, H.wt i ≠ 0 →
    (∀ a b : R, x H i a * x H i b = x H i (a + b)) ∧ (∃ j, H.wt i + H.wt j = 0) ∧
    (∀ ν (u : Rˣ) (a : R), H.w857491 ν u * x H i a = x H i ((u ^ (H.wt i ⬝ᵥ ν) : Rˣ) * a) * H.w857491 ν u) ∧ ∀ j, H.wt j ≠ 0 →
      (H.wt i + H.wt j ≠ 0 → ∀ a ∈ A, ∀ b ∈ A, ∃ y ∈ U H A {v | ∃ p q : ℕ, v = (p + 1) • H.wt i + (q + 1) • H.wt j},
        x H i a * x H j b = x H j b * x H i a * y) ∧
      (H.wt i + H.wt j = 0 → ∃ (m : ℤ) (ν : _), m ∣ c.factorial ∧ H.wt i ⬝ᵥ ν = 2 ∧ ∀ (a b : R) (u : Rˣ),
        2 * u.1 = 2 + m * a * b → x H i a * x H j b = x H j (b * u⁻¹.1) * H.w857491 ν u * x H i (a * u⁻¹.1))
def w271660 : Prop := w461842 (w185926 := (w399838.Y.v836415 1)) (Sₜ := w399838.Y.w632472.top) fun H c _ => ∃ 𝒟 : Finset (w427199 _ ℤ), (∀ δ ∈ 𝒟, ∀ i j, δ i j ≠ 0 → H.wt i ⬝ᵥ 1 = H.wt j ⬝ᵥ 1) ∧
  ∀ (R : Type) [CommRing R] [IsLocalRing R], v364617 c (⊤ : Subring R) → ∀ g : w427199 _ R,
    v298013 H.L g ↔ ∃! δ, δ ∈ 𝒟 ∧ ∃ k ∈ H.K (⊤ : Subring R), (c.factorial : R) • g = δ.map (Int.cast : ℤ → R) * k
def w318497 : Prop := w461842 (w185926 := (w399838.Y.v836415 1)) (Sₜ := w399838.Y.w632472.top) fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F), v364617 c O.toSubring →
  ∀ g ∈ G H Λ (⊤ : Subring F), ((∀ i j, g i j ∈ O) → g ∈ G H Λ O.toSubring) ∧
    ∃ u ∈ w938593 H Λ (⊤ : Subring F) 1, ∃ t ∈ T H (⊤ : Subring F), ∃ k ∈ G H Λ O.toSubring, g = u * t * k
def w229560 : Prop := w461842 (w185926 := (w399838.Y.v836415 1)) (Sₜ := w399838.Y.w632472.top) fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) ϖ, v886995 O ϖ → v364617 c O.toSubring →
  ∀ g ∈ G H Λ (⊤ : Subring F), ∃! ν, (∀ i, H.wt i ∈ Λ → 0 ≤ H.wt i → 0 ≤ H.wt i ⬝ᵥ ν) ∧
    ∃ k ∈ G H Λ O.toSubring, ∃ k' ∈ G H Λ O.toSubring, g = k * H.w857491 ν ϖ * k'
def w316569 : Prop := w461842 (w185926 := (w399838.Y.v836415 1)) (Sₜ := w399838.Y.w632472.top) fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F), v364617 c O.toSubring → ∀ d ∈ O,
  ∀ η ∈ T H (⊤ : Subring F), (∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → ∃ b ∈ O, b * (η i i - 1) = d) → ∀ g ∈ G H Λ (⊤ : Subring F),
    ∀ k ∈ G H Λ O.toSubring, η * g = g * k → ∃ t ∈ T H (⊤ : Subring F), ∀ i j, d ^ c * (t * g) i j ∈ O ∧ d ^ c * (t * g)⁻¹ i j ∈ O
def w604362 : Prop := w461842 (w185926 := (w399838.Y.v836415 1)) (Sₜ := w399838.Y.w632472.top) fun H c Λ => ∀ (O : Type) [CommRing O] (I : Ideal O) [IsAdicComplete I O] [IsLocalRing O],
  v364617 c (⊤ : Subring O) → (∀ t₀ ∈ T H (⊤ : Subring O), (∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → IsUnit (t₀ i i - 1)) →
    ∀ g ∈ G H Λ (⊤ : Subring O), w095252 I g t₀ → ∃ k ∈ G H Λ (⊤ : Subring O), ∃ t ∈ T H (⊤ : Subring O), w095252 I k 1 ∧ k * g = t * k) ∧
  ∀ y₀ y : w295602 _ O, w111766 H y₀ → (∀ i, H.wt i ≠ 0 → IsUnit (ad H.L O y₀ i i)) → (∀ i, (y - y₀) i ∈ I) →
    ∃ k ∈ H.K (⊤ : Subring O), w095252 I k 1 ∧ w111766 H (k *ᵥ y)
def w336033 : Prop := w461842 (w185926 := (w399838.Y.v836415 1)) (Sₜ := w399838.Y.w632472.top) fun H c Λ => ∀ (k : Type) [Field k] [IsAlgClosed k], v364617 c (⊤ : Subring k) →
  (∀ g ∈ G H Λ (⊤ : Subring k), ∃ h ∈ G H Λ (⊤ : Subring k), ∃ t ∈ T H (⊤ : Subring k), ∃ u ∈ w938593 H Λ (⊤ : Subring k) 1, h * g = t * u * h ∧ t * u = u * t) ∧
  (∀ y : w295602 _ k, Module.End.IsSemisimple (toLin' (ad H.L k y)) → ∃ h ∈ H.K (⊤ : Subring k), w111766 H (h *ᵥ y)) ∧
  ∀ t ∈ T H (⊤ : Subring k), ∀ t' ∈ T H (⊤ : Subring k), ∀ h ∈ G H Λ (⊤ : Subring k), h * t = t' * h → ∃ w ∈ N H Λ (⊤ : Subring k), w * t = t' * w
def w259636 : Prop := w461842 (w185926 := (w399838.Y.v836415 1)) (Sₜ := w399838.Y.w632472.top) fun H c Λ => ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
  [IsAdicComplete (maximalIdeal O) O] [IsAlgClosed (ResidueField O)] (σ : O →+* O) (q : ℕ) (θ : w427199 _ O), 2 ≤ q →
  v364617 c (⊤ : Subring O) → (∀ a, σ a - a ^ q ∈ maximalIdeal O) → v298013 H.L θ →
  (∀ i j, θ i j ≠ 0 → (H.wt i ∈ Λ ↔ H.wt j ∈ Λ)) → ∀ g ∈ G H Λ (⊤ : Subring O), ∃ h ∈ G H Λ (⊤ : Subring O), h * g * θ = θ * h.map σ
def w964011 : Prop := w461842 (w185926 := (w399838.Y.v836415 1)) (Sₜ := w399838.Y.w632472.top) fun H c Λ => ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
  [IsAlgClosed (ResidueField O)] (τ : O →+* O) (e : ℕ) (ζ : Oˣ), v364617 c (⊤ : Subring O) → IsUnit (e : O) →
  IsPrimitiveRoot (residue O ζ) e → ζ ^ e = 1 → τ ^ e = 1 → (∀ a, τ a - a ∈ maximalIdeal O) → ∀ g ∈ G H Λ (⊤ : Subring O),
    ((List.range e).map fun j => g.map (τ ^ j : O →+* O)).prod = 1 → ∃ k ∈ G H Λ (⊤ : Subring O), ∃ ν, k * g = H.w857491 ν ζ * k.map τ
end w581521.w476069
