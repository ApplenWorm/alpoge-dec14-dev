import P.M32103
import P.M86607
import P.M25263
import P.M31773
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w293723
open Matrix Complex w063846 NumberField
open w692049 (w793557 w137743 w269440 w555103)
open w306800 (w767388 w528174 w943200 w799124)
def w470206 (S : w911996) : Prop := ∀ D, Top.w976102 D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → w399838.Y.w213904 ((w399838.w814828.w859874 S D).v873474 ((w399838.Y.w943200 D).v873474 (w399838.Y.w943200 r₀))) (w399838.Y.v836415 37) w399838.Y.w943200 fun (c : ℕ) => w399838.Y.w213904 ((w399838.w814828.w859874 S D).v873474 ((w399838.Y.w943200 D).v873474 (w399838.Y.w943200 r₀))) (w399838.Y.v836415 37) w399838.Y.w943200 fun (c' : ℕ) => w399838.Y.w213904 ((w399838.w814828.w859874 S D).v873474 ((w399838.Y.w943200 D).v873474 (w399838.Y.w943200 r₀))) (w399838.Y.v836415 37) w399838.Y.w943200 fun (ζ : ℂ) => 0 < c ∧
  IsAlgebraic ℚ ζ ∧ ∀ p (v : w793557 p) y γ, w686899 v → w943200 D r₀ y → w217210 r₀ (γ r₀) 1 → c' < p → v.σ ζ = ζ → w767388 (S.C D) v y →
    (S.C D).w180751 v.σ y y γ →
    ∃ E e x w 𝔱 δ₀ δ, w528174 (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ w269440 c p ∧ w399838.w814828.w283410 p (p ^ c') δ
variable {n l : ℕ} (H : w555103 n l) (Λ : w476069.v574918 l) {R : Type} [CommRing R] (A : Subring R) (ϖ : Rˣ)
def w485081 : Prop := w476069.w461842 (w185926 := (w399838.Y.v836415 1)) (Sₜ := w399838.Y.w632472.top) fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) ϖ, w476069.v886995 O ϖ → w476069.v364617 c O.toSubring →
  ∀ μ ν b, (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → w875043 H Λ O.toSubring ϖ μ b →
    w875043 H Λ O.toSubring ϖ μ (H.w857491 (-ν) ϖ * b * H.w857491 ν ϖ) → ∃ μ' k₀ k k',
      (∃ w ∈ w476069.G H Λ O.toSubring, ∀ u, w * H.w857491 μ u = H.w857491 μ' u * w) ∧ w564480 H Λ O.toSubring ϖ ν k₀ ∧
      w564480 H Λ O.toSubring ϖ (ν + μ') k ∧ w564480 H Λ O.toSubring ϖ ν k' ∧ b = k₀ * k * H.w857491 μ' ϖ * k'
def w824206 : Prop := w476069.w461842 (w185926 := (w399838.Y.v836415 1)) (Sₜ := w399838.Y.w632472.top) fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) (ϖ : Fˣ), ϖ.1 ∈ O →
  w476069.v364617 c O.toSubring → ∀ ν k, w564480 H Λ O.toSubring ϖ ν k → ∃ B : w427199 _ (Polynomial F),
    (∀ i j, (B i j).natDegree ≤ c) ∧ B.map (Polynomial.eval 0) = k ∧ B.map (Polynomial.eval 1) ∈ w476069.T H O.toSubring ∧
    w564480 H Λ (Polynomial.mapRingHom O.subtype).range (Units.map (Polynomial.C : F →+* Polynomial F).toMonoidHom ϖ) ν B
end w581521.w293723
