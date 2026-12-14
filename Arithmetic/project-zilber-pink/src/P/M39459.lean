import Mathlib
import P.M74077
import P.M58032
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w228282.w468798
open Matrix Complex Filter Topology Metric w810138 w810138.w468798
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {G g r : ℕ} {d e : Type} [Fintype d] [Fintype e]
structure w119941 {Γ : Type} [Group Γ] (π : Γ →* w467740 g) (b : Γ → w772616 g r ℚ) (c : Γ → w599178 r ℚ) : Prop where
  w419095 : ∀ γ, (c γ).IsSymm
  w108574 : ∀ γ δ, b (γ * δ) = b γ + w154094 ℚ (π γ) * b δ
  w040872 : ∀ γ δ, c (γ * δ) = c γ + c δ + (2 : ℚ)⁻¹ • w601501 (b γ) (w154094 ℚ (π γ) * b δ)
def w975990 (H : v460876 g ℝ) (x y : w772616 g r ℝ) : ℝ := (xᵀ * H * y).trace
structure w237768 (h : MvPolynomial d ℂ) (S : Set (w052118 G d e)) (Γ : Subgroup (w467740 G)) (g r : ℕ) extends w949109 S Γ g where
  v : w541248 G → w772616 g r ℝ
  s₁ : w541248 G → w599178 r ℝ
  s₂ : w541248 G → w599178 r ℝ
  b : Γ → w772616 g r ℚ
  c : Γ → w599178 r ℚ
  w692588 : w119941 π b c
  ran : ∀ p ∈ S, w906474 ℝ v {p.2.1} ∧ w906474 ℝ s₁ {p.2.1} ∧ w906474 ℝ s₂ {p.2.1} ∧ (s₁ p.2.1).IsSymm ∧ (s₂ p.2.1).IsSymm
  law : ∀ γ : Γ, ∀ p ∈ S, v (w177209 γ.1 p.2.1) = w154094 ℝ (π γ) * v p.2.1 + w343542 (b γ) ∧ s₂ (w177209 γ.1 p.2.1) = s₂ p.2.1 ∧
    s₁ (w177209 γ.1 p.2.1) = s₁ p.2.1 + w343542 (c γ) + (2 : ℝ)⁻¹ • w601501 (w343542 (b γ)) (w154094 ℝ (π γ) * v p.2.1)
  cr : ∀ p ∈ S, ∀ z, w069117 ℝ v p.2.1 (I • z) = -(w990159 (pr p.2.1) * w069117 ℝ v p.2.1 z) ∧
    w069117 ℝ s₂ p.2.1 (I • z) = w069117 ℝ s₁ p.2.1 z - (2 : ℝ)⁻¹ • w601501 (v p.2.1) (w069117 ℝ v p.2.1 z)
  w609506 : ∀ β, Lift h S β → ∃ C : ℝ, ∀ u ∈ v017302, w975990 (w035300 (pr (β u).2.1)) (v (β u).2.1) (v (β u).2.1) ≤ C * w927159 u ∧
    ∀ i j, |s₂ (β u).2.1 i j| ≤ C * (1 + u.im)
def Stab {Γ : Type} [Group Γ] (π : Γ →* w467740 g) (B : Submodule ℚ (w772616 g r ℚ)) : Prop := ∀ γ, ∀ x ∈ B, w154094 ℚ (π γ) * x ∈ B
def w771220 {Γ : Type} [Group Γ] (π : Γ →* w467740 g) (b : Γ → w772616 g r ℚ) (B : Submodule ℚ (w772616 g r ℚ)) : Prop :=
  ∀ μ : w772616 g r ℚ →ₗ[ℚ] ℚ, (fun γ => μ (b γ)) ∈ v010477 π → ∀ x ∈ B, μ x = 0
def w697320 {Γ : Type} (b : Γ → w772616 g r ℚ) (c : Γ → w599178 r ℚ) (B : Submodule ℚ (w772616 g r ℚ)) (L : Sub r) : Prop :=
  ∀ (l : w599178 r ℚ →ₗ[ℚ] ℚ) (μ : w772616 g r ℚ →ₗ[ℚ] ℚ), (∀ x ∈ B, ∀ y ∈ B, l (w601501 x y) = 0) →
    (∀ γ, l (c γ) + μ (b γ) = 0) → ∀ A ∈ L, l A = 0
structure w399253 {Γ : Type} [Group Γ] (π : Γ →* w467740 g) (b : Γ → w772616 g r ℚ) (c : Γ → w599178 r ℚ)
    (B : Submodule ℚ (w772616 g r ℚ)) (L : Sub r) : Prop where
  w692588 : w119941 π b c
  mean : w693077 π
  w006465 : Stab π B
  mem : ∀ γ, b γ ∈ B ∧ c γ ∈ L
  w561670 : w771220 π b B
  w876437 : w697320 b c B L
variable {h : MvPolynomial d ℂ} {S : Set (w052118 G d e)} {Γ : Subgroup (w467740 G)}
structure w186211 (X : w237768 h S Γ g r) (B : Submodule ℚ (w772616 g r ℚ)) (y : w772616 g r ℝ) : Prop where
  w006465 : Stab X.π B
  mem : ∀ γ, X.b γ ∈ B
  w561670 : w771220 X.π X.b B
  inv : ∀ γ, w154094 ℝ (X.π γ) * y = y
  pt : ∀ p ∈ S, X.v p.2.1 - y ∈ w821985 ℝ B ∧ ∀ x ∈ w821985 ℝ B, w990159 (X.pr p.2.1) * x ∈ w821985 ℝ B
def w062698 (X Y : w237768 h S Γ g r) (v₀ : w772616 g r ℚ) : Prop := Y.tow949109 = X.tow949109 ∧ (∀ x, Y.v x = X.v x - w343542 v₀ ∧
    Y.s₁ x = X.s₁ x - (2 : ℝ)⁻¹ • w601501 (w343542 v₀) (X.v x) ∧ Y.s₂ x = X.s₂ x) ∧
  ∀ γ, Y.b γ = X.b γ + w154094 ℚ (X.π γ) * v₀ - v₀ ∧ Y.c γ = X.c γ + (2 : ℚ)⁻¹ • w601501 (X.b γ) (w154094 ℚ (X.π γ) * v₀) -
    (2 : ℚ)⁻¹ • w601501 v₀ (X.b γ + w154094 ℚ (X.π γ) * v₀)
structure w420888 (X : w237768 h S Γ g r) (𝔫 : Lie g) (B : Submodule ℚ (w772616 g r ℚ)) (L : Sub r) : Prop where
  mon : w351462 ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫
  w881442 : w279396 𝔫 B L
  w159225 : w399253 X.π X.b X.c B L
  w301269 : ∀ p ∈ S, ∀ q ∈ S, X.v p.2.1 - X.v q.2.1 ∈ w821985 ℝ B ∧ X.s₁ p.2.1 - X.s₁ q.2.1 ∈ w821985 ℝ L ∧
    X.s₂ p.2.1 - X.s₂ q.2.1 ∈ w821985 ℝ L
  w831843 : ∀ p ∈ S, (∀ x ∈ B, w990159 (X.pr p.2.1) * w343542 x ∈ w821985 ℝ B ∧ w601501 (X.v p.2.1) (w343542 x) ∈ w821985 ℝ L) ∧
    ∀ a ∈ 𝔫, toR a * X.v p.2.1 ∈ w821985 ℝ B
end
def w944105 (P : ∀ {G g r : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (w052118 G d e)}
    {Γ : Subgroup (w467740 G)}, w237768 h S Γ g r → Prop) : Prop :=
  ∀ (G g r : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (w052118 G d e))
    (Γ : Subgroup (w467740 G)), w925139 h S Γ → IsConnected S → ∀ X : w237768 h S Γ g r, P X

def w275361 : Prop := ∀ (m n : Type) [Fintype m] [Fintype n],
  (∀ (K : Submodule ℚ (Matrix m n ℚ)) (x : Matrix m n ℝ), x ∈ w821985 ℝ K ↔ ∀ l : ℝ →ₗ[ℚ] ℚ, x.map l ∈ K) ∧
  ∀ N : Submodule ℝ (Matrix m n ℝ), (∀ μ : Matrix m n ℝ, (∀ x ∈ N, (μᵀ * x).trace = 0) → ∀ l : ℝ →ₗ[ℚ] ℚ,
    ∀ x ∈ N, ((w343542 (μ.map l))ᵀ * x).trace = 0) → ∃ K : Submodule ℚ (Matrix m n ℚ), w821985 ℝ K = N
def w394188 : Prop := w944105 fun X => ∀ v₀, ∃ Y, w062698 X Y v₀
def w084190 : Prop := w585370 → w530718 → w394188
def w646686 : Prop := w944105 fun {_ g r _ _ _ _ _ S _} X => ∀ K, Stab X.π K → ∃ P : w772616 g r ℝ →ₗ[ℝ] w772616 g r ℝ,
  (∀ x, P x ∈ w821985 ℝ K) ∧ (∀ x ∈ w821985 ℝ K, P x = x) ∧ (∀ γ x, P (w154094 ℝ (X.π γ) * x) = w154094 ℝ (X.π γ) * P x) ∧
    ∀ p ∈ S, ∀ x y, w975990 (w035300 (X.pr p.2.1)) (P x) y = w975990 (w035300 (X.pr p.2.1)) x (P y)
def w295572 : Prop := w983438 → w527224 → w744042 → w646686
def w783883 : Prop := w944105 fun {_ g r _ _ _ _ _ S _} X => ∀ K, Stab X.π K → (∀ γ, X.b γ ∈ K) →
  ∃ y : w772616 g r ℝ, (∀ γ, w154094 ℝ (X.π γ) * y = y) ∧ ∀ p ∈ S, X.v p.2.1 - y ∈ w821985 ℝ K
def w439603 : Prop := w383021 → w585370 → w710860 → w507425 → w872626 → w558988 → w943318 → w646686 → w783883
def w301589 : Prop := ∀ (g r : ℕ) (Γ : Type) [Group Γ] (π : Γ →* w467740 g) (b : Γ → w772616 g r ℚ) (K : Submodule ℚ (w772616 g r ℚ)),
  w693077 π → (∀ γ δ, b (γ * δ) = b γ + w154094 ℚ (π γ) * b δ) →
    (∀ μ : w772616 g r ℚ →ₗ[ℚ] ℚ, (∀ x ∈ K, μ x = 0) → (fun γ => μ (b γ)) ∈ v010477 π) →
    ∃ v₀ : w772616 g r ℚ, ∀ γ, b γ + w154094 ℚ (π γ) * v₀ - v₀ ∈ K
def w109557 : Prop := w944105 fun {_ g r _ _ _ _ _ S _} X =>
  (∀ μ : w772616 g r ℚ, (fun γ => (μᵀ * X.b γ).trace) ∈ v010477 X.π →
    ∀ p ∈ S, ∀ q ∈ S, ((w343542 μ)ᵀ * (X.v p.2.1 - X.v q.2.1)).trace = 0) ∧
  ∀ μ : w772616 g r ℝ, (∀ p ∈ S, ∀ q ∈ S, (μᵀ * (X.v p.2.1 - X.v q.2.1)).trace = 0) → ∀ l : ℝ →ₗ[ℚ] ℚ,
    (fun γ => ((μ.map l)ᵀ * X.b γ).trace) ∈ v010477 X.π
def w387992 : Prop := w872523 → w593234 → w301589 → w394188 → w783883 → w109557
def w462992 : Prop := w944105 fun {_ _ _ _ _ _ _ _ S _} X =>
  ∀ x ∈ Submodule.span ℝ {x | ∃ p ∈ S, ∃ q ∈ S, x = X.v p.2.1 - X.v q.2.1},
    (∀ γ, w154094 ℝ (X.π γ) * x ∈ Submodule.span ℝ {x | ∃ p ∈ S, ∃ q ∈ S, x = X.v p.2.1 - X.v q.2.1}) ∧
    ∀ p ∈ S, w990159 (X.pr p.2.1) * x ∈ Submodule.span ℝ {x | ∃ p ∈ S, ∃ q ∈ S, x = X.v p.2.1 - X.v q.2.1}
def w953824 : Prop := w943318 → w056011 → w462992
def w352017 : Prop := w944105 fun X => ∃ v₀ Y B y, w062698 X Y v₀ ∧ w186211 Y B y
def w775530 : Prop := w593234 → w275361 → w301589 → w394188 → w783883 → w109557 → w462992 → w352017
def w481495 : Prop := w944105 fun {_ g r _ _ _ _ _ S _} X => ∀ B, Stab X.π B → ∀ χ : w772616 g r ℝ →ₗ[ℝ] ℝ,
  (∀ γ, ∀ x ∈ w821985 ℝ B, χ (w154094 ℝ (X.π γ) * x) = χ x) →
    ∃ C : ℝ, ∀ p ∈ S, ∀ x ∈ w821985 ℝ B, χ x ^ 2 ≤ C * w975990 (w035300 (X.pr p.2.1)) x x
def w289572 : Prop := w585370 → w056011 → w646686 → w481495
def w905866 : Prop := w944105 fun {_ g r _ _ _ _ _ S _} X => ∀ B y, w186211 X B y → ∀ (l : w599178 r ℝ →ₗ[ℝ] ℝ) (χ : w772616 g r ℝ →ₗ[ℝ] ℝ),
  (∀ x ∈ w821985 ℝ B, ∀ x' ∈ w821985 ℝ B, l (w601501 x x') = 0) → (∀ γ, l (w343542 (X.c γ) + w601501 (w343542 (X.b γ)) y) = χ (w343542 (X.b γ))) →
    (∀ x ∈ w821985 ℝ B, χ x = 0) ∧ ∀ p ∈ S, ∀ q ∈ S, l (X.s₂ p.2.1 - X.s₂ q.2.1) = 0 ∧
      l (X.s₁ p.2.1 - X.s₁ q.2.1 + (2 : ℝ)⁻¹ • w601501 (X.v p.2.1 - X.v q.2.1) y) = 0
def w692218 : Prop := w383021 → w585370 → w710860 → w530718 → w872626 → w809543 → w943318 → w056011 → w481495 → w905866
def w926680 : Prop := w944105 fun {_ _ _ _ _ _ _ _ S _} X => ∀ B y, w186211 X B y →
  ∀ 𝔫, w351462 ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫 →
    ∃ v₁ Y L, w062698 X Y v₁ ∧ w420888 Y 𝔫 B L ∧ ∀ γ, w154094 ℚ (X.π γ) * v₁ = v₁
def w265522 : Prop := w593234 → w056011 → w275361 → w394188 → w905866 → w926680
def w969794 : Prop := ∀ (g r : ℕ) (Γ : Type) [Group Γ] (π : Γ →* w467740 g) (b : Γ → w772616 g r ℚ) c B L, w399253 π b c B L →
  ∀ (l : Γ → w599178 r ℚ →ₗ[ℚ] ℚ) (q : Γ → w772616 g r ℚ →ₗ[ℚ] w772616 g r ℚ →ₗ[ℚ] ℚ) (μ : Γ → w772616 g r ℚ →ₗ[ℚ] ℚ) (m : Γ → ℚ),
    (∀ A, (fun γ => l γ A) ∈ v010477 π) → (∀ x y, (fun γ => q γ x y) ∈ v010477 π) → (∀ x, (fun γ => μ γ x) ∈ v010477 π) →
    m ∈ v010477 π → (∀ γ, l γ (c γ) + q γ (b γ) (b γ) + μ γ (b γ) + m γ = 0) →
    ∀ γ, (∀ A ∈ L, l γ A = 0) ∧ (∀ x ∈ B, q γ x x = 0 ∧ μ γ x = 0) ∧ m γ = 0
def w544347 : Prop := w872523 → w300114 → w969794
def w350496 : Prop := ∀ (g r : ℕ) (Γ : Type) [Group Γ] (π : Γ →* w467740 g) (b : Γ → w772616 g r ℚ) c B L, w399253 π b c B L →
  ∀ a, w238469 a → w626047 π ℚ a → ∀ x ∈ B, ∀ A ∈ L, ∃ (s : Finset Γ) (t : Γ → ℚ), ∀ Y : v460876 (g + r) ℚ, w155687 Y →
    v602622 0 a x A * Y - Y * v602622 0 a x A =
      ∑ γ ∈ s, t γ • (v453658 (w154094 ℚ (π γ)) (b γ) (c γ) * Y * (v453658 (w154094 ℚ (π γ)) (b γ) (c γ))⁻¹ - Y)
def w342442 : Prop := w819929 → w867821 → w872523 → w969794 → w350496

end w228282.w468798
