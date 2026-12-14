import P.M66537

set_option autoImplicit false
noncomputable section
namespace w581521.w380013
open Matrix IsLocalRing
open w692049 (w555103)
structure w193074 (p ε : ℕ) (K F : Type) [Field K] [Field F] where
  ι : K →+* F
  W : ValuationSubring K
  O : ValuationSubring F
  ϖ : Kˣ
  v : Fˣ
  ζ : Fˣ
  σ : K ≃+* K
  s : F ≃+* F
  τ : F ≃+* F
  int : ∀ a, ι a ∈ O ↔ a ∈ W
  w630540 : w476069.v886995 W ϖ ∧ w476069.v886995 O v ∧ ϖ.1 = p ∧ v.1 ^ ε = p ∧ p.Prime ∧ 0 < ε
  w619158 : IsAdicComplete (maximalIdeal W) W ∧ IsAdicComplete (maximalIdeal O) O ∧ IsAlgClosed (ResidueField W) ∧
    IsAlgClosed (ResidueField O)
  w670872 : (∀ a, s (ι a) = ι (σ a)) ∧ s v = v ∧ τ v = ζ * v ∧ τ ζ = ζ ∧ τ ^ ε = 1 ∧ ζ ^ ε = 1 ∧ (∀ x, τ x = x ↔ ∃ a, ι a = x) ∧
    ∀ i : ℕ, (ζ.1 ^ i - 1) / v ∈ O → ε ∣ i
  iso : ∀ x, (s x ∈ O ↔ x ∈ O) ∧ (τ x ∈ O ↔ x ∈ O) ∧ (x ∈ O → (s x - x ^ p) / v ∈ O ∧ (τ x - x) / v ∈ O ∧
    ∃ P : Polynomial W, P.eval₂ (ι.comp W.subtype) v = x)
variable {p : ℕ} (e : Loc p)
def Loc.v463352 (τ : ℂ ≃+* ℂ) : Prop := ∀ a, e.v.ν (τ a) = e.v.ν a
structure Loc.v753664 {ε : ℕ} {F : Subfield ℂ} (T : w193074 p ε e.K F) : Prop where
  base : (∀ a, (T.ι a : ℂ) = a) ∧ T.W = e.W ∧ T.ϖ = e.ϖ ∧ T.σ = e.σ ∧ ∀ x : F, x ∈ T.O ↔ e.v.ν x ≤ 1
  ext : ∀ g ∈ ({T.s, T.τ} : Set (F ≃+* F)), ∃ τ, e.v463352 τ ∧ ∀ x : F, (g x : ℂ) = τ x
  root : ∀ d, d ∣ ε → ∀ (Γ : Subgroup (ℂ ≃+* ℂ)) (Q : Type) [Group Q] (φ : Γ →* Q), (∀ τ, τ ∈ Γ ↔ e.v463352 τ ∧ ∀ a ∈ e.K, τ a = a) →
    Nat.card Q ∣ d → ∀ x, IsAlgebraic e.K x → (∀ τ, φ τ = 1 → τ.1 x = x) → x ∈ F ∧
      (x ≠ 0 → ∃ r : ℤ, e.v.ν x = e.v.ν (T.v.1 : F) ^ ((ε / d : ℕ) * r))
def w994896 : Prop := ∀ p (e : Loc p) (F : IntermediateField e.K ℂ) (x y : ℂ), Algebra.IsAlgebraic e.K F → IsAlgebraic F x →
  Polynomial.aeval y (minpoly F x) = 0 → ∃ τ, e.v463352 τ ∧ (∀ a ∈ F, τ a = a) ∧ τ x = y
def w564983 : Prop := ∀ p (e : Loc p) ε, 0 < ε → ε < p → ∃ (F : Subfield ℂ) (T : w193074 p ε e.K F), e.v753664 T
def w083165 : Prop := w460388 → w994896 → w564983
def w164138 : Prop := w476069.v783589 fun H c Λ => ∀ (K F : Type) [Field K] [Field F] (ι : K →+* F), w476069.v364617 c (⊤ : Subring K) →
  ∀ g : w427199 _ K, g.map ι ∈ w476069.G H Λ ⊤ → g ∈ w476069.G H Λ ⊤
def w876214 : Prop := ∀ s : w681938, ∃ ε c, 0 < ε ∧ ∀ p (e : Loc p), e.tow681938 = s → c < p → ∀ (F : Subfield ℂ) (T : w193074 p ε e.K F), e.v753664 T →
  ∀ Λ ϱ (B : ℕ), e.v261831 Λ ϱ → (∀ i j, e.v.ν (ϱ i j) ≤ p ^ B) → ∃ t ∈ w476069.T e.H ⊤, ∃ w457498 ∈ w476069.G e.H Λ (⊤ : Subring F),
    w457498.map F.subtype = ϱ * t ∧ (∀ i j, (p : F) ^ (c * B) * w457498 i j ∈ T.O) ∧
      ∀ g ∈ ({T.s, T.τ} : Set (F ≃+* F)), w457498⁻¹ * w457498.map g ∈ w476069.N e.H Λ T.O.toSubring
def w287713 : Prop := w164138 → w876214
def w687506 : Prop := w476069.v783589 fun H c Λ => ∀ μ, (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → ∀ (F : Type) [Field F] (O : ValuationSubring F) (v : Fˣ),
  w476069.v886995 O v → w476069.v364617 c O.toSubring → ∀ k ∈ w476069.G H Λ O.toSubring, (∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → k i j / v ∈ O) →
    ∃ Z : w295602 _ F, w135607 H μ Λ Z ∧ (∀ i, Z i / v ∈ O) ∧ w925180 H μ (k * ex H Z)
def w047994 {n : ℕ} {F : Type} [Field F] (O : ValuationSubring F) (v : Fˣ) (k : w427199 n F) : Prop := ∀ i j, (k - 1) i j / v ∈ O
def w811879 : Prop := w476069.v783589 fun {n _} H c Λ => ∀ p ε (K F : Type) [Field K] [Field F] (T : w193074 p ε K F) μ b ϱ, c + 2 * ε < p →
  (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → w293723.w875043 H Λ T.W.toSubring T.ϖ μ b → b.map T.σ = b → ϱ ∈ w476069.G H Λ ⊤ →
  ϱ⁻¹ * b.map T.ι * ϱ ∈ w476069.T H ⊤ → (∀ g ∈ ({T.s, T.τ} : Set (F ≃+* F)), ϱ⁻¹ * ϱ.map g ∈ w476069.N H Λ T.O.toSubring) →
  ∃ h ∈ w476069.G H Λ (⊤ : Subring K), (∃ k ∈ w476069.G H Λ T.W.toSubring, h⁻¹ * b * h.map T.σ = k * H.w857491 μ T.ϖ) ∧
    (∀ i j, (p : F) * (ϱ⁻¹ * h.map T.ι) i j ∈ T.O) ∧
    (∀ j ∈ w476069.G H Λ (⊤ : Subring K), w047994 T.O T.v (ϱ⁻¹ * j.map T.ι * ϱ) → h⁻¹ * j * h ∈ w476069.G H Λ T.W.toSubring) ∧
    h⁻¹ * h.map (T.σ ^ (n.factorial * ε.factorial * (p ^ (n.factorial * ε.factorial) - 1)) : K ≃+* K) ∈ w476069.G H Λ T.W.toSubring ∧
    ∃ w ∈ w476069.N H Λ (⊤ : Subring F), ∃ k ∈ w476069.G H Λ T.O.toSubring, w047994 T.O T.v k ∧ w925180 H μ ((ϱ * w)⁻¹ * h.map T.ι * k)
def w170018 : Prop := w476069.w275654 → w476069.w193571 → w811879
def w663274 : Prop := w564983 → w164138 → w876214 → w687506 → w811879 → w101002

end w581521.w380013
