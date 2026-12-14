import Mathlib
import P.M17385
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w228282.w468798
open Matrix Complex Filter Topology Metric w810138 w810138.w468798
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def v010477 {g : ℕ} {Γ : Type} [Group Γ] (π : Γ →* w467740 g) : Subalgebra ℚ (Γ → ℚ) :=
  Algebra.adjoin ℚ (Set.range fun (x : w768082 g × w768082 g) γ => ((π γ).1 x.1 x.2 : ℚ))
def w693077 {g : ℕ} {Γ : Type} [Group Γ] (π : Γ →* w467740 g) : Prop := ∀ 𝓕 : Set (Γ → ℚ), 𝓕.Finite → 𝓕 ⊆ v010477 π →
  ∃ (s : Finset Γ) (t : Γ → ℚ), ∑ δ ∈ s, t δ = 1 ∧ ∀ f ∈ 𝓕, ∀ γ, ∑ δ ∈ s, t δ * f (γ * δ) = ∑ δ ∈ s, t δ * f δ
def w626047 {g : ℕ} {Γ : Type} [Group Γ] (π : Γ →* w467740 g) (R : Type) [Field R] (a : v460876 g R) : Prop :=
  ∃ (s : Finset Γ) (t : Γ → R), a = ∑ γ ∈ s, t γ • (w154094 R (π γ) - 1) ∧
    ∀ b : v460876 g R, a * b - b * a = ∑ γ ∈ s, t γ • (w919917 R (π γ) b - b)
def w035300 {g : ℕ} (v : w541248 g) : v460876 g ℝ := -(Matrix.J (Fin g) ℝ * w990159 v)
def w283547 {p : Type} (A : Matrix p p ℤ) : Matrix p p ℝ := A.map (Int.cast : ℤ → ℝ)

def w983438 : Prop := ∀ g : ℕ, (∃ R : w286859 g (w768082 g), (∀ γ, R.ρ γ = γ.1) ∧ (∀ a, R.w832235 a = a) ∧ ∀ v, w061024 R.Hp (w990159 v) = w035300 v) ∧
  ∃ R : w286859 g Unit, (∀ γ, R.ρ γ = 1) ∧ ∀ a, R.w832235 a = 0
def w874917 : Prop := w383021 → w585370 → w710860 → w507425 → w983438
def w527224 : Prop := ∀ (g : ℕ) (p q : Type) [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] (R : w286859 g p),
  (∀ R' : w286859 g q, (∃ Z : w286859 g (p ⊕ q), (∀ γ, Z.ρ γ = fromBlocks (R.ρ γ) 0 0 (R'.ρ γ)) ∧
      ∀ a, Z.w832235 a = fromBlocks (R.w832235 a) 0 0 (R'.w832235 a)) ∧
    ∃ Z : w286859 g (p × q), ∀ γ, Z.ρ γ = kroneckerMap (· * ·) (R.ρ γ) (R'.ρ γ)) ∧
  ∃ Z : w286859 g (p × q), (∀ γ, Z.ρ γ = blockDiagonal fun _ => R.ρ γ) ∧ (∀ a, Z.w832235 a = blockDiagonal fun _ => R.w832235 a) ∧
    ∀ A, w061024 Z.Hp A = blockDiagonal fun _ => w061024 R.Hp A
def w196864 : Prop := w710860 → w527224
def w007165 : Prop := ∀ (g : ℕ) (Γ : Type) [Group Γ] (π : Γ →* w467740 g) (𝓕 : Set (Γ → ℚ)), 𝓕.Finite → 𝓕 ⊆ v010477 π →
  ∃ (p : Type) (_ : Fintype p) (_ : DecidableEq p) (R : w286859 g p), ∀ f ∈ 𝓕, ∃ a : p → p → ℚ,
    ∀ γ, f γ = ∑ i, ∑ j, a i j * (R.ρ (π γ) i j : ℚ)
def w929248 : Prop := w983438 → w527224 → w007165
def w943318 : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (w052118 G d e))
  (Γ : Subgroup (w467740 G)), w925139 h S Γ → IsPreconnected S → ∀ φ : w052118 G d e → ℝ, (∀ p ∈ S, AnalyticAt ℝ φ p) →
    (∀ β : ℂ → w052118 G d e, AnalyticAt ℂ β 0 → (∀ᶠ t in 𝓝 0, β t ∈ S) → fderiv ℝ (fun t => φ (β t)) 0 1 = 0) →
    ∀ p ∈ S, ∀ q ∈ S, φ p = φ q
def w144929 : Prop := w980996 → w943318
def w744042 : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (w052118 G d e))
  (Γ : Subgroup (w467740 G)), w925139 h S Γ → IsConnected S → ∀ (g : ℕ) (X : w949109 S Γ g) (p : Type) [Fintype p]
    [DecidableEq p] (R : w286859 g p) (K : Submodule ℚ (p → ℚ)),
    (∀ γ : Γ, ∀ x ∈ K, (R.ρ (X.π γ)).map (Int.cast : ℤ → ℚ) *ᵥ x ∈ K) → ∃ P : Matrix p p ℝ, P * P = P ∧
      (∀ y, P *ᵥ y = y ↔ y ∈ Submodule.span ℝ ((fun (x : p → ℚ) i => (x i : ℝ)) '' (K : Set (p → ℚ)))) ∧
      (∀ q ∈ S, (w061024 R.Hp (w990159 (X.pr q.2.1)) * P).IsSymm) ∧ ∀ γ : Γ, P * w283547 (R.ρ (X.π γ)) = w283547 (R.ρ (X.π γ)) * P
def w612151 : Prop := w383021 → w851666 → w710860 → w989819 → w961996 → w943318 → w744042
def w593234 : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (w052118 G d e))
  (Γ : Subgroup (w467740 G)), w925139 h S Γ → IsConnected S → ∀ (g : ℕ) (X : w949109 S Γ g), w693077 X.π
def w923789 : Prop := w527224 → w007165 → w744042 → w593234
def w278169 : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (w052118 G d e))
  (Γ : Subgroup (w467740 G)), w925139 h S Γ → IsConnected S → ∀ (g : ℕ) (X : w949109 S Γ g) (p : Type) [Fintype p]
    [DecidableEq p] (R : w286859 g p), ∀ q ∈ S, ∀ q' ∈ S, R.w832235 (w990159 (X.pr q.2.1) - w990159 (X.pr q'.2.1)) ∈
      Submodule.span ℝ (Set.range fun γ : Γ => w283547 (R.ρ (X.π γ)) - 1)
def w341041 : Prop := w983438 → w527224 → w961996 → w278169
def w056011 : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (w052118 G d e))
  (Γ : Subgroup (w467740 G)), w925139 h S Γ → IsConnected S → ∀ (g : ℕ) (X : w949109 S Γ g),
    (∀ q ∈ S, ∀ q' ∈ S, w626047 X.π ℝ (w990159 (X.pr q.2.1) - w990159 (X.pr q'.2.1))) ∧
    ∀ 𝔫, w351462 ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫 → ∀ a ∈ 𝔫, w626047 X.π ℚ a
def w846295 : Prop := w522359 → w983438 → w527224 → w542447 → w278169 → w056011
def w872523 : Prop := ∀ (g : ℕ) (Γ : Type) [Group Γ] (π : Γ →* w467740 g), ∀ f ∈ v010477 π, (fun γ => f γ⁻¹) ∈ v010477 π ∧
  (∀ δ δ', (fun γ => f (δ * γ * δ')) ∈ v010477 π) ∧ ∃ (n : ℕ) (u w : Fin n → Γ → ℚ),
    (∀ k, u k ∈ v010477 π ∧ w k ∈ v010477 π) ∧ ∀ γ δ, f (γ * δ) = ∑ k, u k γ * w k δ
def w300114 : Prop := ∀ (g : ℕ) (Γ : Type) [Group Γ] (π : Γ →* w467740 g) (𝒩 : Submodule ℚ (Γ → ℚ)) (ι : Type) [Fintype ι]
  (m t : ι → Γ → ℚ), (∀ f ∈ v010477 π, ∀ n ∈ 𝒩, f * n ∈ 𝒩) → (∀ n ∈ 𝒩, ∀ δ, (fun γ => n (γ * δ)) ∈ 𝒩) →
    (∀ a, m a ∈ v010477 π ∧ ∀ δ, (fun γ => t a (γ * δ) - t a γ) ∈ 𝒩) → (fun γ => ∑ a, m a γ * t a γ) ∈ 𝒩 →
    ∀ δ, (fun γ => ∑ a, m a δ * t a γ) ∈ 𝒩
def w403384 : Prop := w872523 → w300114
def w787754 : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (w052118 G d e))
  (Γ : Subgroup (w467740 G)), w925139 h S Γ → IsConnected S → ∀ (g : ℕ) (X : w949109 S Γ g) 𝔫,
    w351462 ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫 → (∀ a ∈ 𝔫, a ∈ w162415 (𝔫 : Set (v460876 g ℚ))) ∧
      ∀ γ : Γ, ∀ a ∈ 𝔫, w919917 ℚ (X.π γ) a ∈ 𝔫
def w793563 : Prop := w585370 → w710860 → w709517 → w800264 → w749681 → w787754

end w228282.w468798
