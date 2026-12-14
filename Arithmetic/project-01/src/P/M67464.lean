import Mathlib
import P.M39459
import P.M55112
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w228282.w468798
open Matrix Complex Filter Topology Metric w810138 w810138.w468798
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {g r : ℕ} {d e : Type} [Fintype d] [Fintype e]
structure w402664 (h : MvPolynomial d ℂ) (S : Set (w052118 (g + r) d e)) (Γ : Subgroup (w467740 (g + r))) : Prop where
  w511153 : w925139 h S Γ
  conn : IsConnected S
  w462907 : ∀ γ ∈ Γ, w419489 γ
  mem : ∀ p ∈ S, sym p.2.1 ∈ w982834 g r
  w609506 : ∀ β, Lift h S β → ∃ C : ℝ, ∀ u ∈ v017302, ∀ i j, |(w833695 (sym (β u).2.1) i j).im| ≤ C * (1 + u.im)
def w794025 {h : MvPolynomial d ℂ} {S : Set (w052118 (g + r) d e)} {Γ : Subgroup (w467740 (g + r))} (X : w237768 h S Γ g r) : Prop :=
  (∀ x, X.pr x = w074208 (v918804 (sym x)) ∧ X.v x = w340883 (sym x) ∧ X.s₁ x = (w833695 (sym x)).map re ∧ X.s₂ x = (w833695 (sym x)).map im) ∧
  ∀ γ : Γ, (X.π γ).1 = w769232 γ.1.1 ∧ v886128 γ.1.1 = v453658 (w154094 ℚ (X.π γ)) (X.b γ) (X.c γ)
def w153331 (Γ : Subgroup (w467740 (g + r))) (A : v460876 (g + r) ℚ) : Prop := ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → w467740 (g + r)),
  (∀ i, γ i ∈ Γ) ∧ ∀ Y, w155687 Y → A * Y - Y * A = ∑ i, c i • (v886128 (γ i).1 * Y * v886128 (γ i)⁻¹.1 - Y)
structure w560405 (B : Set (w300491 (g + r))) (Γ : Subgroup (w467740 (g + r))) (𝔩 : Lie (g + r)) (𝔫 : Lie g) : Prop where
  w831843 : ∀ T ∈ B, w228282.w496948 𝔩 T ∧ B ⊆ w228282.v460018 𝔩 T ∧ v970510 𝔫 (v918804 T) ∧ ∀ T' ∈ B, v918804 T' ∈ w810138.v460018 𝔫 (v918804 T)
  span : ∀ A ∈ 𝔩, w153331 Γ A
  shape : ∃ (v₀ : w772616 g r ℚ) (s₀ : w599178 r ℚ) (B₁ : Submodule ℚ (w772616 g r ℚ)) (L : Sub r), s₀.IsSymm ∧ w279396 𝔫 B₁ L ∧
    w773707 (v453658 1 v₀ s₀) (mk false 𝔫 B₁ L) 𝔩
  w323419 : ∀ a ∈ 𝔫, a ∈ w162415 (𝔫 : Set (v460876 g ℚ))
  w050415 : ∀ γ ∈ Γ, w419489 γ ∧ (∀ T ∈ B, v089970 γ.1 T ∈ B) ∧ w773707 (v886128 (w769232 γ.1)) 𝔫 𝔫
  least : ∀ 𝔪 : Lie g, (∀ T ∈ B, ∀ T' ∈ B, w040329 (v918804 T') - w040329 (v918804 T) ∈ w398963 𝔪) → 𝔫 ≤ 𝔪
def w016332 {G : ℕ} (Γ : Subgroup (w467740 G)) (𝒵 : Set (v460876 G ℂ × ℂ)) : Prop :=
  ∀ (k : ℕ) (Φ : MvPolynomial (w768082 G × w768082 G) ℂ), Φ.IsHomogeneous (2 * k) →
    (∀ z ∈ 𝒵, ∀ γ ∈ Γ, MvPolynomial.eval (fun x => (z.1 * w154094 ℂ γ) x.1 x.2) Φ = MvPolynomial.eval (fun x => z.1 x.1 x.2) Φ) →
    ∀ z ∈ 𝒵, MvPolynomial.eval (fun x => z.1 x.1 x.2) Φ =
      z.2 ^ (2 * k) * MvPolynomial.eval (fun x => (1 : v460876 G ℂ) x.1 x.2) Φ
def w007618 {n : Type} (c : (d → ℂ) → Matrix n n ℂ) (a : d → ℂ) : Prop := ∀ ψ : (d → ℂ) → ℂ, AnalyticAt ℂ ψ a →
  (∃ D ∈ 𝓝 a, w305501 D ψ) → (∀ᶠ w in 𝓝 a, ∀ z, w069117 ℂ c w z = 0 → fderiv ℂ ψ w z = 0) → ∀ᶠ w in 𝓝 a, ψ w = ψ a
def w409063 (γ : v460876 g ℂ) (𝔫 : Lie g) : Prop := (∀ z : v460876 g ℚ, (∀ a ∈ 𝔫, z * a = a * z) → γ * w228282.toC z = w228282.toC z * γ) ∧
  ∀ a ∈ w228282.v015092 𝔫, γ * a * γ⁻¹ ∈ w228282.v015092 𝔫
def w612081 (𝔫 : Lie g) (c : v460876 (g + r) ℂ) : Prop := c ∈ symplecticGroup (Fin (g + r)) ℂ ∧
  (∀ j, c *ᵥ low ℂ g j = low ℂ g j ∨ c *ᵥ low ℂ g j = -low ℂ g j) ∧ w409063 (w769232 c) 𝔫
def w938593 (𝔫 : Lie g) (A : v460876 (g + r) ℂ) : Prop := ∃ a v S, w238469 a ∧ S.IsSymm ∧ A = v602622 0 a v S ∧
  (∀ z : v460876 g ℚ, (∀ b ∈ 𝔫, z * b = b * z) → a * w228282.toC z = w228282.toC z * a) ∧ ∀ b ∈ w228282.v015092 𝔫, a * b - b * a ∈ w228282.v015092 𝔫
end

def w232756 : Prop := ∀ (g r : ℕ) (x : w541248 (g + r)), sym x ∈ w982834 g r → AnalyticAt ℂ (fun y => w074208 (v918804 (sym y))) x ∧
  w906474 ℝ (fun y => w340883 (sym y)) {x} ∧ w906474 ℝ (fun y => (w833695 (sym y)).map re) {x} ∧ w906474 ℝ (fun y => (w833695 (sym y)).map im) {x} ∧
  ∀ z, w069117 ℝ (fun y => w340883 (sym y)) x (I • z) = -(w040329 (v918804 (sym x)) * w069117 ℝ (fun y => w340883 (sym y)) x z) ∧
    w069117 ℝ (fun y => (w833695 (sym y)).map im) x (I • z) = w069117 ℝ (fun y => (w833695 (sym y)).map re) x z -
      (2 : ℝ)⁻¹ • w601501 (w340883 (sym x)) (w069117 ℝ (fun y => w340883 (sym y)) x z)
def w500975 : Prop := w383021 → w851666 → w232756
def w806324 : Prop := ∀ (g r : ℕ), ∀ T ∈ w499241 (g + r),
  w975990 (w814766 (v918804 T)) (w340883 T) (w340883 T) ≤ -((w040329 T).toBlocks₁₂).trace
def w582121 : Prop := ∀ (g r : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (w052118 (g + r) d e)) Γ,
  w402664 h S Γ → ∃ X : w237768 h S Γ g r, w794025 X
def w188653 : Prop := v972529 → w867821 → w907858 → w490032 → w530718 → w232756 → w806324 → w582121
def w099932 : Prop := ∀ (g r : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (w052118 (g + r) d e)) Γ,
  w402664 h S Γ → ∃ 𝔩 𝔫, w560405 ((fun p => sym p.2.1) '' S) Γ 𝔩 𝔫
def w653333 : Prop := v972529 → w997614 → w819929 → w867821 → w907858 → w781981 → w573018 → w537219 → w490032 → w776300 → w749681 → w056011 → w787754 → w582121 → w352017 → w926680 →
  w350496 → w099932
def w178629 : Prop := ∀ (g r : ℕ) (B : Set (w300491 (g + r))) Γ 𝔩 𝔫, w560405 B Γ 𝔩 𝔫 → ∀ T ∈ B, ∀ w431854, B ⊆ w228282.v460018 w431854 T → 𝔩 ≤ w431854
def w408971 : Prop := v972529 → w556393 → w997614 → w819929 → w867821 → w781981 → w573018 → w537219 → w178629
def w694770 : Prop := ∀ (g r : ℕ) (𝔩 : Lie (g + r)) (T : w300491 (g + r)),
  (∀ (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (w052118 (g + r) d e)) Γ, w402664 h S Γ →
    (∃ w579066 σ, ContinuousAt σ w579066 ∧ ∀ᶠ w in 𝓝 w579066, (w, σ w) ∈ S ∧ sym (σ w).1 ∈ w228282.v460018 𝔩 T) →
      ∀ q ∈ S, sym q.2.1 ∈ w228282.v460018 𝔩 T) ∧
  ∀ (α : ℂ → w541248 (g + r)) (Δ : Set ℂ), IsPreconnected Δ → AnalyticOnNhd ℂ α Δ → (∀ u ∈ Δ, sym (α u) ∈ w982834 g r) →
    ∀ u ∈ Δ, (∀ᶠ t in 𝓝 u, sym (α t) ∈ w228282.v460018 𝔩 T) → ∀ t ∈ Δ, sym (α t) ∈ w228282.v460018 𝔩 T
def w289560 : Prop := w710860 → w980996 → w781981 → w232756 → w694770
def w856818 : Prop := ∀ (g r : ℕ) (𝔩 : Lie (g + r)) (α : ℂ → w541248 (g + r)), AnalyticAt ℂ α 0 →
  (∀ᶠ t in 𝓝 0, sym (α t) ∈ w228282.v460018 𝔩 (sym (α 0))) → sym (deriv α 0) ∈ w481299 𝔩 (sym (α 0))
def w366205 : Prop := w710860 → w781981 → w232756 → w856818
def w719271 : Prop := ∀ (g r : ℕ) (B : Set (w300491 (g + r))) Γ 𝔩 𝔫, w560405 B Γ 𝔩 𝔫 → B.Nonempty → ∀ γ ∈ Γ,
  w217070 4 (w769232 γ.1) 1 ∨ w217070 4 (w769232 γ.1) (-1) → w409063 (w769232 (w154094 ℂ γ)) 𝔫
def w575650 : Prop := v972529 → w973823 → w997614 → w810138.w171972 → w867821 → w907858 → w719271
def w576888 : Prop := ∀ (G : ℕ) (d : Type) [Fintype d] (h : MvPolynomial d ℂ) (S : Set (w052118 G d (w768082 G × w768082 G))) Γ
  (w517287 : w541248 G → v460876 G ℂ) (s : (d → ℂ) → w541248 G) (w656176 : (d → ℂ) → v460876 G ℂ) (a : d → ℂ), w925139 h S Γ → IsPreconnected S →
    (∀ p ∈ S, w906474 ℂ w517287 {p.2.1} ∧ ∀ γ ∈ Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ w517287 (w177209 γ p.2.1) = ε • (w154094 ℂ γ * w517287 p.2.1)) →
    (∀ β, Lift h S β → ∀ i j, w623612 (fun u => w517287 (β u).2.1 i j) ∧ w623612 fun u => (β u).2.2 (i, j)) →
    AnalyticAt ℂ s a → w906474 ℂ w656176 {a} → w656176 a = w517287 (s a) → (w656176 a).det ≠ 0 →
    (∀ᶠ w in 𝓝 a, (w, s w, fun x : w768082 G × w768082 G => w656176 w x.1 x.2) ∈ S) → w007618 (fun w => w656176 w * (w517287 (s w))⁻¹) a →
    w016332 Γ ((fun p : w052118 G d (w768082 G × w768082 G) => ((of fun i j => p.2.2 (i, j)) * (w517287 p.2.1).adjugate, (w517287 p.2.1).det)) '' S)
def w724789 : Prop := w383021 → w314287 → w980996 → w424354 → w576888
def w559638 : Prop := ∀ (g r : ℕ) (Γ : Subgroup (w467740 (g + r))) 𝒵 (𝔫 : Lie g) τ, w016332 Γ 𝒵 → w810138.w496948 𝔫 τ →
  (∀ γ ∈ Γ, w419489 γ ∧ w409063 (w769232 (w154094 ℂ γ)) 𝔫) → ∀ z ∈ 𝒵, z.2 ≠ 0 → w612081 𝔫 (z.2⁻¹ • z.1)
def w180593 : Prop := w556393 → w311857 → w867821 → w559638
def w313873 : Prop := ∀ (g r : ℕ) (d : Type) [Fintype d] [DecidableEq d] (𝔫 : Lie g) (c : (d → ℂ) → v460876 (g + r) ℂ) a,
  w906474 ℂ c {a} → c a = 1 → (∀ᶠ w in 𝓝 a, w612081 𝔫 (c w)) → ∀ A ∈ Submodule.span ℂ (Set.range fun i => v407895 c i a), w938593 𝔫 A
def w416795 : Prop := w383021 → w851666 → w819929 → w313873
def w792789 : Prop := ∀ (g r : ℕ) (𝔫 : Lie g) τ (N : Submodule ℂ (w772616 g r ℂ)) (x : w772616 g r ℂ), w810138.w496948 𝔫 τ →
  (∀ a ∈ w228282.v015092 𝔫, a * x ∈ N ∧ ∀ y ∈ N, a * y ∈ N) → ∃ y, x - y ∈ N ∧ ∀ a ∈ w228282.v015092 𝔫, a * y = 0
def w700561 : Prop := v804937 → w311857 → w792789
def w004331 : Prop := ∀ (g : ℕ) (𝔫 : Lie g) τ (a : v460876 g ℂ), w810138.w496948 𝔫 τ → w238469 a →
  (∀ z : v460876 g ℚ, (∀ b ∈ 𝔫, z * b = b * z) → a * w228282.toC z = w228282.toC z * a) → (∀ b ∈ w228282.v015092 𝔫, a * b - b * a ∈ w228282.v015092 𝔫) →
    ∃ ζ, a - ζ ∈ w228282.v015092 𝔫 ∧ w238469 ζ ∧ ζ * v708981 (w040329 τ) = v708981 (w040329 τ) * ζ ∧ (∀ b ∈ w228282.v015092 𝔫, ζ * b = b * ζ) ∧
      (∀ z, (∀ b ∈ w228282.v015092 𝔫, z * b = b * z) → ζ * z = z * ζ) ∧ ∀ y, (∀ b ∈ w228282.v015092 𝔫, b *ᵥ y = 0) → ζ *ᵥ y = 0
def w468159 : Prop := w556393 → w311857 → w004331
def w901557 : Prop := ∀ (g r : ℕ) (𝔫 : Lie g) (B : Submodule ℚ (w772616 g r ℚ)) (L : Sub r) (T : w300491 (g + r))
  (H : Submodule ℂ (v460876 (g + r) ℂ)), w279396 𝔫 B L → w228282.w496948 (mk false 𝔫 B L) T → (∀ a ∈ 𝔫, a ∈ w162415 (𝔫 : Set (v460876 g ℚ))) →
    w598045 H → (∀ A ∈ H, w938593 𝔫 A) → (∀ A ∈ mk false 𝔫 B L, ∀ (V : Submodule ℂ (v460876 (g + r) ℂ)) t a v S, w238469 a → S.IsSymm →
      (∀ x ∈ H, ∀ z ∈ V, x * z - z * x ∈ V) → (∀ x ∈ H, x * v602622 t a v S - v602622 t a v S * x ∈ V) →
      w228282.toC A * v602622 t a v S - v602622 t a v S * w228282.toC A ∈ V) →
    ∀ A ∈ mk false 𝔫 B L, ∃ x ∈ H, ev T (w228282.toC A) = ev T x
def w903270 : Prop := w819929 → w781981 → w537219 → w792789 → w004331 → w901557
def w424917 : Prop := ∀ (g r : ℕ) (B : Set (w300491 (g + r))) Γ 𝔩 𝔫 (H : Submodule ℂ (v460876 (g + r) ℂ)), w560405 B Γ 𝔩 𝔫 →
  w598045 H → (∀ γ ∈ Γ, w337852 H (w919917 ℂ γ)) → (∀ A ∈ H, w938593 𝔫 A) → ∀ T ∈ B, ∀ A ∈ 𝔩, ∃ x ∈ H, ev T (w228282.toC A) = ev T x
def w238603 : Prop := w819929 → w867821 → w781981 → w573018 → w901557 → w424917

end w228282.w468798
