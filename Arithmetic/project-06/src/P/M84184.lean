module
public import P.M98485

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.Loc
open Polynomial NumberField IsDedekindDomain w439130.w966260.Core

structure v996760 (L : Type) [Field L] [NumberField L] (ι : Type) where
  ρ : ι → L
  inj : Function.Injective ρ
  w006465 : ∀ (γ : L ≃ₐ[ℚ] L) (i : ι), ∃ j, γ (ρ i) = ρ j
  i₀ : ι

section
variable {L : Type} [Field L] [NumberField L]

def w961495 (w : w682678 L) (q : ℕ) (N : ℤ) (y : L) : Prop := w.valuation L y ≤ w.valuation L ((q : L) ^ N)

def w746031 (w : w682678 L) (γ : L ≃ₐ[ℚ] L) : Prop := ∀ y : L, w.valuation L (γ y) = w.valuation L y

def v996760.w623087 {ι : Type} (Φ : v996760 L ι) (w : w682678 L) (i : ι) : Prop :=
  ∃ γ : L ≃ₐ[ℚ] L, w746031 w γ ∧ γ (Φ.ρ Φ.i₀) = Φ.ρ i

def v992012 {ι : Type} (ρ : ι → L) (w : w682678 L) (q B : ℕ) : Prop :=
  (∀ i, w961495 w q (-B) (ρ i)) ∧ ∀ i j, i ≠ j → w.valuation L ((q : L) ^ B) ≤ w.valuation L (ρ i - ρ j)

def v996760.w488775 {ι : Type} (Φ : v996760 L ι) (w : w682678 L) (q B : ℕ) : Prop := v992012 Φ.ρ w q B
end

def w384056 (a : ℚ[X]) (h : ℝ) : Prop :=
  ∃ M : ℕ, 0 < M ∧ Real.log M ≤ h ∧ ∀ k, ∃ z : ℤ, a.coeff k = z / M ∧ v023688 z ≤ h

def w968437 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : w682678 L) (q : ℕ) (N : ℤ) (r : ℚ), Over w q → r ≠ 0 →
    (w961495 w q N (r : L) ↔ N ≤ padicValRat q r)

def w293232 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ι : Type) [Fintype ι] (Φ : v996760 L ι) (y : ι → L),
    (∀ (γ : L ≃ₐ[ℚ] L) i j, γ (Φ.ρ i) = Φ.ρ j → γ (y i) = y j) →
    ∃ a : ℚ[X], a.degree < Fintype.card ι ∧ ∀ i, aeval (Φ.ρ i) a = y i

def w065392 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ι : Type) [Fintype ι] (Φ : v996760 L ι) (w : w682678 L) (q B : ℕ) (a : ℚ[X]),
    Over w q → Φ.w488775 w q B → a.degree < Fintype.card ι → (∀ i, w961495 w q 0 (aeval (Φ.ρ i) a)) →
    ∀ k, a.coeff k ≠ 0 → -(2 * Fintype.card ι * B : ℤ) ≤ padicValRat q (a.coeff k)

def w684050 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ι : Type) [Fintype ι] (Φ : v996760 L ι) (w : w682678 L) (q B : ℕ) (N : ℤ) (a : ℚ[X]),
    Over w q → Φ.w488775 w q B → a.degree < Fintype.card ι →
    (∀ k, a.coeff k ≠ 0 → N + Fintype.card ι * B ≤ padicValRat q (a.coeff k)) →
    ∀ i, w961495 w q N (aeval (Φ.ρ i) a)

def w615724 : Prop :=
  ∀ (G : Type) [AddCommGroup G] (q : ℕ) (H : Finset (AddSubgroup G)), q.Prime → H.card < q →
    (∀ h ∈ H, h ≠ ⊤ ∧ ∀ g : G, q • g ∈ h) → ∃ g : G, ∀ h ∈ H, g ∉ h

def w885179 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : w682678 L) (q : ℕ) (γ : L ≃ₐ[ℚ] L), Over w q → γ ≠ 1 →
    ∃ y : L, IsIntegral ℤ y ∧ ¬ w961495 w q (padicValNat q (Nat.card (L ≃ₐ[ℚ] L)) + 1) (γ y - y)

def w348885 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (G : Type) [AddCommGroup G] (w : w682678 L) (q C r : ℕ) (f : Fin r → G →+ L)
    (g₀ : G) (C₀ : ℕ), Over w q → (∀ j g, w961495 w q 0 (f j g)) → (∀ j, ∃ g, ¬ w961495 w q C (f j g)) →
    ∃ g, ∀ j, ¬ w961495 w q (C₀ + r * C) (f j (g₀ + (q ^ C₀) • g))

open Classical in
def w353198 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : w682678 L) (q C : ℕ) (S H : Subgroup (L ≃ₐ[ℚ] L)) (θ : L),
    Over w q → S ≤ H → (∀ g : L ≃ₐ[ℚ] L, w.valuation L (g θ) ≤ 1) → (∀ g ∉ S, ¬ w961495 w q C (g θ - θ)) →
    ∀ γ ∉ H, ∃ k, ¬ w961495 w q (Nat.card H * C)
      (γ ((∏ h : H, (X - Polynomial.C ((h : L ≃ₐ[ℚ] L) θ))).coeff k) -
        (∏ h : H, (X - Polynomial.C ((h : L ≃ₐ[ℚ] L) θ))).coeff k)

open Classical in
def w798843 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : w682678 L) (S H : Subgroup (L ≃ₐ[ℚ] L)) (θ : L),
    S ≤ H → (∀ g : L ≃ₐ[ℚ] L, w.valuation L (g θ) ≤ 1) → (∀ g ∉ S, w.valuation L (g θ - θ) = 1) →
    ∀ γ ∉ H, ∃ k, w.valuation L
      (γ ((∏ h : H, (X - Polynomial.C ((h : L ≃ₐ[ℚ] L) θ))).coeff k) -
        (∏ h : H, (X - Polynomial.C ((h : L ≃ₐ[ℚ] L) θ))).coeff k) = 1

def w009048 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ι : Type) [Fintype ι] (Φ : v996760 L ι) (w : w682678 L) (q C : ℕ),
    Over w q → (C = (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 4 ∨
      C = 0 ∧ Nat.card (L ≃ₐ[ℚ] L) < q ∧ ∀ h, w827422 w h → h (Φ.ρ Φ.i₀) = Φ.ρ Φ.i₀) →
    ∃ a : ℚ[X], a.degree < Fintype.card ι ∧ (∀ i, w961495 w q 0 (aeval (Φ.ρ i) a)) ∧
      ∀ i ≠ Φ.i₀, w.valuation L ((q : L) ^ C) ≤ w.valuation L (aeval (Φ.ρ i) a - aeval (Φ.ρ Φ.i₀) a)

def w130921 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ι : Type) [Fintype ι] (Φ : v996760 L ι) (w : w682678 L) (q N : ℕ),
    Over w q → ∃ a : ℚ[X], a.degree < Fintype.card ι ∧
      ∀ i, (Φ.w623087 w i → w961495 w q N (aeval (Φ.ρ i) a - 1)) ∧ (¬ Φ.w623087 w i → w961495 w q N (aeval (Φ.ρ i) a))

def w061140 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ι : Type) [Fintype ι] (Φ : v996760 L ι) (S : Finset ℕ) (w : ℕ → w682678 L)
    (B N : ℕ → ℕ) (a : ℕ → ℚ[X]),
    (∀ q ∈ S, Over (w q) q ∧ Φ.w488775 (w q) q (B q) ∧ (a q).degree < Fintype.card ι ∧
      ∀ i, w961495 (w q) q 0 (aeval (Φ.ρ i) (a q))) →
    ∃ b : ℚ[X], b.degree < Fintype.card ι ∧
      w384056 b (∑ q ∈ S, (N q + 4 * Fintype.card ι * B q) * Real.log q + 2 * Fintype.card ι + 2) ∧
      (∀ q ∈ S, ∀ i, w961495 (w q) q (N q) (aeval (Φ.ρ i) (b - a q))) ∧ (∀ i, aeval (Φ.ρ i) b ≠ 0) ∧
      Function.Injective fun i => aeval (Φ.ρ i) b

def w109401 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ι : Type) [Fintype ι] (Φ : v996760 L ι) (τ : L →+* ℂ) (B N : ℝ) (y : ι → ℂ),
    0 ≤ B → 0 ≤ N →
    (∀ i, ∃ j, τ (Φ.ρ j) = starRingEnd ℂ (τ (Φ.ρ i)) ∧ y j = starRingEnd ℂ (y i)) →
    (∀ i, ‖τ (Φ.ρ i)‖ ≤ Real.exp B ∧ ‖y i‖ ≤ 2 * Fintype.card ι) →
    (∀ i j, i ≠ j → Real.exp (-B) ≤ ‖τ (Φ.ρ i - Φ.ρ j)‖) →
    ∃ b : ℚ[X], b.degree < Fintype.card ι ∧ w384056 b (N + 6 * Fintype.card ι * (B + 2)) ∧
      ∀ i, ‖τ (aeval (Φ.ρ i) b) - y i‖ ≤ Real.exp (-N)

end w439130.w966260.Loc
