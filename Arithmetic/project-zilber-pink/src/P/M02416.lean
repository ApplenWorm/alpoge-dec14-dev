import P.M94514
import P.M86607
import P.M32157
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013
open Matrix IsLocalRing
open w692049 (w555103)
variable {p : ℕ} (e : Loc p)
def w475937 : Prop := w476069.w461842 (w185926 := (w399838.Y.v836415 2)) (Sₜ := w399838.Y.w632472.top) fun H c Λ => ∀ (K F : Type) [Field K] [Field F] (ι : K →+* F), w476069.v364617 c (⊤ : Subring K) →
  ∀ g : w427199 _ K, g.map ι ∈ w476069.G H Λ ⊤ → g ∈ w476069.G H Λ ⊤
def w907736 : Prop := ∀ s : w681938, w399838.Y.w213904 (w399838.Y.w943200 s) (w399838.Y.v836415 2) w399838.Y.w943200 fun ε => w399838.Y.w213904 (w399838.Y.w943200 s) (w399838.Y.v836415 2) w399838.Y.w943200 fun c => 0 < ε ∧ ∀ p (e : Loc p), e.tow681938 = s → c < p → ∀ (F : Subfield ℂ) (T : w193074 p ε e.K F), e.v753664 T →
  ∀ Λ ϱ (B : ℕ), e.v261831 Λ ϱ → (∀ i j, e.v.ν (ϱ i j) ≤ p ^ B) → ∃ t ∈ w476069.T e.H ⊤, ∃ w457498 ∈ w476069.G e.H Λ (⊤ : Subring F),
    w457498.map F.subtype = ϱ * t ∧ (∀ i j, (p : F) ^ (c * B) * w457498 i j ∈ T.O) ∧
      ∀ g ∈ ({T.s, T.τ} : Set (F ≃+* F)), w457498⁻¹ * w457498.map g ∈ w476069.N e.H Λ T.O.toSubring
def w031623 : Prop := w476069.w461842 (w185926 := (w399838.Y.v836415 2)) (Sₜ := w399838.Y.w632472.top) fun H c Λ => ∀ μ, (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → ∀ (F : Type) [Field F] (O : ValuationSubring F) (v : Fˣ),
  w476069.v886995 O v → w476069.v364617 c O.toSubring → ∀ k ∈ w476069.G H Λ O.toSubring, (∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → k i j / v ∈ O) →
    ∃ Z : w295602 _ F, w135607 H μ Λ Z ∧ (∀ i, Z i / v ∈ O) ∧ w925180 H μ (k * ex H Z)
def w667185 : Prop := w476069.w461842 (w185926 := (w399838.Y.v836415 2)) (Sₜ := w399838.Y.w632472.top) fun {n _} H c Λ => ∀ p ε (K F : Type) [Field K] [Field F] (T : w193074 p ε K F) μ b ϱ, c + 2 * ε < p →
  (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → w293723.w875043 H Λ T.W.toSubring T.ϖ μ b → b.map T.σ = b → ϱ ∈ w476069.G H Λ ⊤ →
  ϱ⁻¹ * b.map T.ι * ϱ ∈ w476069.T H ⊤ → (∀ g ∈ ({T.s, T.τ} : Set (F ≃+* F)), ϱ⁻¹ * ϱ.map g ∈ w476069.N H Λ T.O.toSubring) →
  ∃ h ∈ w476069.G H Λ (⊤ : Subring K), (∃ k ∈ w476069.G H Λ T.W.toSubring, h⁻¹ * b * h.map T.σ = k * H.w857491 μ T.ϖ) ∧
    (∀ i j, (p : F) * (ϱ⁻¹ * h.map T.ι) i j ∈ T.O) ∧
    (∀ j ∈ w476069.G H Λ (⊤ : Subring K), w047994 T.O T.v (ϱ⁻¹ * j.map T.ι * ϱ) → h⁻¹ * j * h ∈ w476069.G H Λ T.W.toSubring) ∧
    h⁻¹ * h.map (T.σ ^ (n.factorial * ε.factorial * (p ^ (n.factorial * ε.factorial) - 1)) : K ≃+* K) ∈ w476069.G H Λ T.W.toSubring ∧
    ∃ w ∈ w476069.N H Λ (⊤ : Subring F), ∃ k ∈ w476069.G H Λ T.O.toSubring, w047994 T.O T.v k ∧ w925180 H μ ((ϱ * w)⁻¹ * h.map T.ι * k)
def w082373 : Prop := w476069.w259636 → w476069.w964011 → w667185
def w303901 : Prop := w564983 → w475937 → w907736 → w031623 → w667185 → w887725
end w581521.w380013
