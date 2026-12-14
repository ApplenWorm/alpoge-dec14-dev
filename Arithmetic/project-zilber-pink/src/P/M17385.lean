import Mathlib
import P.M64212
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w228282.w468798
open Matrix Complex Filter Topology Metric w810138 w810138.w468798
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure Lift {G : ℕ} {d e : Type} [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (w052118 G d e))
    (β : ℂ → w052118 G d e) : Prop where
  w464246 : AnalyticOnNhd ℂ β v017302
  mem : ∀ u ∈ v017302, β u ∈ S
  w050328 : ∃ C : ℝ, ∀ u ∈ v017302, ‖(β u).1‖ ≤ C * Real.exp (C * u.im) ∧
    ‖MvPolynomial.eval (β u).1 h‖⁻¹ ≤ C * Real.exp (C * u.im)
def w743514 (φ : ℂ → ℝ) : Prop := ∀ ε > 0, ∃ Y : ℝ, ∀ u : ℂ, |u.re| ≤ 1 → Y ≤ u.im → φ u ≤ ε * u.im
def w623612 (F : ℂ → ℂ) : Prop := ∃ C : ℝ, ∀ u : ℂ, |u.re| ≤ 1 → 1 ≤ u.im → ‖F u‖ ≤ C * Real.exp (C * u.im)

def w850570 : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (w052118 G d e))
  (Γ : Subgroup (w467740 G)), w925139 h S Γ → ∀ f : ℂ → d → ℂ, AnalyticOnNhd ℂ f v017302 →
    (∀ u ∈ v017302, MvPolynomial.eval (f u) h ≠ 0) → ∃ 𝓑 : Set (ℂ → v996760 G e), 𝓑.Finite ∧
      (∀ β ∈ 𝓑, AnalyticOnNhd ℂ β v017302 ∧ ∀ u ∈ v017302, (f u, β u) ∈ S) ∧
      ∀ u ∈ v017302, ∀ q, (f u, q) ∈ S → ∃ γ ∈ Γ, ∃ β ∈ 𝓑, q = w468274 γ (β u)
def w023611 : Prop := w490032 → w526187 → w850570
def w872626 : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (w052118 G d e))
  (Γ : Subgroup (w467740 G)), w925139 h S Γ → IsPreconnected S → ∀ φ : w052118 G d e → ℝ, (∀ p ∈ S, AnalyticAt ℝ φ p) →
    (∀ γ ∈ Γ, ∀ p ∈ S, φ (p.1, w468274 γ p.2) = φ p) →
    (∀ (β : ℂ → w052118 G d e) (u : ℂ), AnalyticAt ℂ β u → (∀ᶠ t in 𝓝 u, β t ∈ S) → 0 ≤ w183201 (fun t => φ (β t)) u) →
    (∀ β, Lift h S β → w743514 fun u => φ (β u)) → ∀ p ∈ S, ∀ q ∈ S, φ p = φ q
def w162009 : Prop := w106873 → w980996 → v952115 → w850570 → w872626
def w275580 : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial d ℂ) (f : (d → ℂ) → ℂ), h ≠ 0 →
  AnalyticOnNhd ℂ f {w | MvPolynomial.eval w h ≠ 0} →
    (∀ a : ℂ → d → ℂ, AnalyticOnNhd ℂ a v017302 → (∀ u ∈ v017302, MvPolynomial.eval (a u) h ≠ 0) →
      (∃ C : ℝ, ∀ u ∈ v017302, ‖a u‖ ≤ C * Real.exp (C * u.im) ∧
        ‖MvPolynomial.eval (a u) h‖⁻¹ ≤ C * Real.exp (C * u.im)) → w623612 fun u => f (a u)) →
    ∃ (N : ℕ) (P : MvPolynomial d ℂ), ∀ w, MvPolynomial.eval w h ≠ 0 →
      MvPolynomial.eval w h ^ N * f w = MvPolynomial.eval w P
def w198690 : Prop := w183544 → w275580
def w424354 : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (w052118 G d e))
  (Γ : Subgroup (w467740 G)), w925139 h S Γ → ∀ F : w052118 G d e → ℂ, (∀ p ∈ S, AnalyticAt ℂ F p) →
    (∀ γ ∈ Γ, ∀ p ∈ S, F (p.1, w468274 γ p.2) = F p) → (∀ β, Lift h S β → w623612 fun u => F (β u)) →
    w073487 S Prod.fst F
def w652244 : Prop := w490032 → w183544 → w850570 → w275580 → w424354
def w809543 : Prop := ∀ k : ℂ → ℂ, DifferentiableOn ℂ k v017302 → (∃ C : ℝ, ∀ u ∈ v017302, |(k u).im| ≤ C * (1 + u.im)) →
  w743514 fun u => |(k u).re|
def w156506 : Prop := w946119 → w809543
def w530718 : Prop := ∀ (g : ℕ) (β : ℂ → w541248 g), AnalyticOnNhd ℂ β v017302 → Set.MapsTo β v017302 (w624951 g) →
  ∃ C : ℝ, ∀ u ∈ v017302, (∀ p, ‖β u p‖ ≤ C * w927159 u) ∧ ∀ i j, |w990159 (β u) i j| ≤ C * w927159 u
def w889797 : Prop := w585370 → w153466 → w710860 → w946119 → w530718
def w558988 : Prop := ∀ (p r : Type) [Fintype p] [DecidableEq p] [Fintype r] (H K : ℂ → Matrix p p ℝ)
  (y q : ℂ → Matrix p r ℝ) (u0 : ℂ), w906474 ℝ H {u0} → w906474 ℝ K {u0} → w906474 ℝ y {u0} → w906474 ℝ q {u0} →
    (∀ᶠ u in 𝓝 u0, (H u).PosDef ∧ ∀ w : ℂ, w069117 ℝ H u w = H u * w069117 ℝ K u (I * w) ∧
      H u * w069117 ℝ y u w = w069117 ℝ q u (I * w)) →
    0 ≤ w183201 (fun u => Real.sqrt (1 + ((y u)ᵀ * H u * y u).trace)) u0 ∧
    (w183201 (fun u => Real.sqrt (1 + ((y u)ᵀ * H u * y u).trace)) u0 = 0 → w069117 ℝ y u0 1 = 0)
def w541827 : Prop := w383021 → w558988

end w228282.w468798
