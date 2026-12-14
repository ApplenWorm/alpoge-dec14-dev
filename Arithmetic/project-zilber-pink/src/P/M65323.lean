import Mathlib
import P.M04243

set_option autoImplicit false
noncomputable section
namespace w810138.w468798
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

abbrev w768082 (g : ℕ) := Fin g ⊕ Fin g
abbrev w612121 (g : ℕ) := {p : Fin g × Fin g // p.1 ≤ p.2}
abbrev w541248 (g : ℕ) := w612121 g → ℂ
def sym (v : w541248 g) : w300491 g :=
  of fun i j => if h : i ≤ j then v ⟨(i, j), h⟩ else v ⟨(j, i), le_of_not_ge h⟩
def w074208 (τ : w300491 g) : w541248 g := fun p => τ p.1.1 p.1.2
def w624951 (g : ℕ) : Set (w541248 g) := {v | sym v ∈ w499241 g}
def w177209 (γ : w467740 g) (v : w541248 g) : w541248 g := w074208 (v089970 γ.1 (sym v))
def w473444 (τ : w300491 g) : v460876 g ℝ :=
  fromBlocks (τ.map re * (τ.map im)⁻¹) (-(τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re))
    (τ.map im)⁻¹ (-((τ.map im)⁻¹ * τ.map re))
def w990159 (v : w541248 g) : v460876 g ℝ := w473444 (sym v)
def w522554 {R : Type} [CommRing R] (a : v460876 g R) : Prop :=
  aᵀ * Matrix.J (Fin g) R + Matrix.J (Fin g) R * a = 0
def w154094 (R : Type) [CommRing R] (γ : w467740 g) : v460876 g R := γ.1.map (Int.cast : ℤ → R)
def w919917 (R : Type) [CommRing R] (γ : w467740 g) (b : v460876 g R) : v460876 g R := w154094 R γ * b * w154094 R γ⁻¹
def pp (J : v460876 g ℝ) : Submodule ℝ (v460876 g ℝ) :=
  LinearMap.ker (LinearMap.mulRight ℝ J + LinearMap.mulLeft ℝ J)
def ev (τ : w300491 g) (a : v460876 g ℂ) : w300491 g := fromCols (1 : w300491 g) (-τ) * a * fromRows τ (1 : w300491 g)
def w196211 (J : v460876 g ℝ) : Prop :=
  J * J = -1 ∧ w522554 J ∧ (-(Matrix.J (Fin g) ℝ * J)).PosDef
def v645707 (J : v460876 g ℝ) (U : Submodule ℝ (v460876 g ℝ)) : Prop := ∀ a ∈ U, J * a - a * J ∈ U
def w162415 {R n : Type} [CommRing R] [Fintype n] (U : Set (Matrix n n R)) : Submodule R (Matrix n n R) :=
  Submodule.span R {c | ∃ a ∈ U, ∃ b ∈ U, c = a * b - b * a}
def w306318 (R : Type) [Field R] [CharZero R] (Γ : Subgroup (w467740 g)) (a : v460876 g ℚ) : Prop :=
  ∃ (s : Finset (w467740 g)) (c : w467740 g → ℚ), (∀ γ ∈ s, γ ∈ Γ) ∧ ∀ b : v460876 g R,
    a.map (Rat.cast : ℚ → R) * b - b * a.map (Rat.cast : ℚ → R) = ∑ γ ∈ s, (c γ : R) • (w919917 R γ b - b)

section
variable (𝕜 : Type) [RCLike 𝕜] {E m n : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
def w906474 (f : E → Matrix m n 𝕜) (s : Set E) : Prop := ∀ i j, AnalyticOnNhd 𝕜 (fun x => f x i j) s
def w069117 (f : E → Matrix m n 𝕜) (x v : E) : Matrix m n 𝕜 := of fun i j => fderiv 𝕜 (fun y => f y i j) x v
end
def w183201 (f : ℂ → ℝ) (u : ℂ) : ℝ :=
  fderiv ℝ (fun z => fderiv ℝ f z 1) u 1 + fderiv ℝ (fun z => fderiv ℝ f z I) u I
def v017302 : Set ℂ := {u | 0 < u.im}
def w927159 (u : ℂ) : ℝ := ‖u + I‖ ^ 2 / u.im

def w061024 {p : Type} (Hp : p → p → MvPolynomial (w768082 g × w768082 g) ℝ) (J : v460876 g ℝ) : Matrix p p ℝ :=
  of fun i j => MvPolynomial.eval (fun e => J e.1 e.2) (Hp i j)
structure w286859 (g : ℕ) (p : Type) [Fintype p] [DecidableEq p] where
  ρ : w467740 g →* Matrix p p ℤ
  w832235 : v460876 g ℝ →ₗ[ℝ] Matrix p p ℝ
  Hp : p → p → MvPolynomial (w768082 g × w768082 g) ℝ
  pos : ∀ v ∈ w624951 g, (w061024 Hp (w990159 v)).PosDef
  inv : ∀ γ, ∀ v ∈ w624951 g, ((ρ γ).map (Int.cast : ℤ → ℝ))ᵀ * w061024 Hp (w990159 (w177209 γ v)) *
    (ρ γ).map (Int.cast : ℤ → ℝ) = w061024 Hp (w990159 v)
  w107538 : ∀ v ∈ w624951 g, ∀ w : w541248 g, w069117 ℝ (fun y => w061024 Hp (w990159 y)) v w = w061024 Hp (w990159 v) * w832235 (w069117 ℝ w990159 v (I • w))

structure w369767 (g : ℕ) (m : Type) [Fintype m] where
  Γ : Subgroup (w467740 g)
  Ω : Set (w541248 g)
  x : w541248 g → m → ℂ
  isOpen : IsOpen Ω
  w795163 : ∀ γ ∈ Γ, ∀ v ∈ Ω, (den γ.1 (sym v)).det ≠ 0
  w050415 : ∀ γ ∈ Γ, ∀ v ∈ Ω, w177209 γ v ∈ Ω ∧ x (w177209 γ v) = x v
  w464246 : AnalyticOnNhd ℂ x Ω
  w729444 : ∀ v ∈ Ω, ∃ f : w612121 g → m, Function.Injective (fderiv ℂ (fun y p => x y (f p)) v)
  proper : ∀ K : Set (m → ℂ), IsCompact K → ∃ K' ⊆ Ω, IsCompact K' ∧
    ∀ v ∈ Ω, x v ∈ K → ∃ γ ∈ Γ, w177209 γ v ∈ K'

def w634623 {d : Type} (P : Polynomial (MvPolynomial d ℂ)) (w : d → ℂ) (y : ℂ) : ℂ :=
  (P.map (MvPolynomial.eval w)).eval y
def w073487 {E d : Type} (D : Set E) (ξ : E → d → ℂ) (φ : E → ℂ) : Prop :=
  ∃ P : Polynomial (MvPolynomial d ℂ), P ≠ 0 ∧ ∀ w ∈ D, w634623 P (ξ w) (φ w) = 0
def w305501 {d : Type} (D : Set (d → ℂ)) (φ : (d → ℂ) → ℂ) : Prop := w073487 D id φ
def w531691 {d : Type} (u0 : ℂ) (a : ℂ → d → ℂ) : Prop :=
  ∀ P : MvPolynomial d ℂ, (∀ᶠ u in 𝓝 u0, MvPolynomial.eval (a u) P = 0) → P = 0

structure w591428 {m : Type} [Fintype m] (U : w369767 g m) (v1 : w541248 g) where
  w517287 : w541248 g → v460876 g ℂ
  μ : w541248 g → ℂ
  f : w612121 g → m
  W : Set (w541248 g)
  B : w612121 g → w541248 g → v460876 g ℂ
  w681595 : w906474 ℂ w517287 U.Ω
  w163620 : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∃ κ : ℂ, κ ≠ 0 ∧ w517287 (w177209 γ v) = κ • (w154094 ℂ γ * w517287 v)
  flag : ∀ v ∈ U.Ω, (w517287 v).toBlocks₁₂ = sym v * (w517287 v).toBlocks₂₂
  isOpen : IsOpen W
  mem : v1 ∈ W
  sub : W ⊆ U.Ω
  w667821 : ∀ v ∈ W, Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v)
  w835628 : AnalyticOnNhd ℂ μ W
  ne : ∀ v ∈ W, μ v ≠ 0 ∧ (w517287 v).det ≠ 0
  w587397 : ∀ k, w906474 ℂ (B k) W
  conn : ∀ v ∈ W, ∀ w, w069117 ℂ (fun y => (μ y)⁻¹ • w517287 y) v w =
    ((μ v)⁻¹ • w517287 v) * ∑ k, fderiv ℂ (fun y => U.x y (f k)) v w • B k v
  w846424 : ∀ j, w073487 W (fun v p => U.x v (f p)) (fun v => U.x v j)
  w474799 : ∀ k i j, w073487 W (fun v p => U.x v (f p)) (fun v => B k v i j)

structure w273579 (d ι : Type) where
  P : ι → Polynomial (MvPolynomial d ℂ)
  h : MvPolynomial d ℂ
  ne : h ≠ 0
  lc : ∀ j, (P j).leadingCoeff ∣ h
  sep : ∀ j, ∃ u v, u * P j + v * Polynomial.derivative (P j) = Polynomial.C h

abbrev v996760 (g : ℕ) (e : Type) := w541248 g × (e → ℂ)
abbrev w052118 (g : ℕ) (d e : Type) := (d → ℂ) × v996760 g e
def w468274 {e : Type} (γ : w467740 g) (q : v996760 g e) : v996760 g e := (w177209 γ q.1, q.2)
section
variable {m d e : Type} [Fintype m] [Fintype d] [Fintype e]
def w897359 (U : w369767 g m) (Q : w273579 d (m ⊕ e)) (w : d → ℂ) (q : v996760 g e) : Prop :=
  MvPolynomial.eval w Q.h ≠ 0 ∧ q.1 ∈ U.Ω ∧ ∀ j, w634623 (Q.P j) w (Sum.elim (U.x q.1) q.2 j) = 0
def w364208 (U : w369767 g m) (Q : w273579 d (m ⊕ e)) : Set (w052118 g d e) :=
  {p | ∃ σ : (d → ℂ) → v996760 g e, AnalyticAt ℂ σ p.1 ∧ σ p.1 = p.2 ∧ ∀ᶠ w in 𝓝 p.1, w897359 U Q w (σ w)}
structure w925139 (h : MvPolynomial d ℂ) (S : Set (w052118 g d e)) (Γ : Subgroup (w467740 g)) : Prop where
  ne : h ≠ 0
  mem : ∀ p ∈ S, MvPolynomial.eval p.1 h ≠ 0 ∧ ∀ γ ∈ Γ, (den γ.1 (sym p.2.1)).det ≠ 0
  w050415 : ∀ γ ∈ Γ, ∀ p ∈ S, (p.1, w468274 γ p.2) ∈ S
  loc : ∀ w579066, MvPolynomial.eval w579066 h ≠ 0 → ∃ r > 0, ∃ 𝓑 : Set ((d → ℂ) → v996760 g e), 𝓑.Finite ∧
    (∀ σ ∈ 𝓑, AnalyticOnNhd ℂ σ (Metric.ball w579066 r) ∧ ∀ w ∈ Metric.ball w579066 r, (w, σ w) ∈ S) ∧
    ∀ p ∈ S, p.1 ∈ Metric.ball w579066 r → ∃ γ ∈ Γ, ∃ σ ∈ 𝓑, p.2 = w468274 γ (σ p.1)
  inj : ∀ p ∈ S, ∃ W ∈ 𝓝 p, Set.InjOn Prod.fst (S ∩ W)
structure w949109 (S : Set (w052118 g d e)) (Γ : Subgroup (w467740 g)) (g' : ℕ) where
  pr : w541248 g → w541248 g'
  π : Γ →* w467740 g'
  w464246 : ∀ p ∈ S, AnalyticAt ℂ pr p.2.1 ∧ pr p.2.1 ∈ w624951 g'
  w163620 : ∀ γ : Γ, ∀ p ∈ S, pr (w177209 γ.1 p.2.1) = w177209 (π γ) (pr p.2.1)
structure w351462 (S : Set (w541248 g)) (Γ : Subgroup (w467740 g)) (𝔫 : LieSubalgebra ℚ (v460876 g ℚ)) : Prop where
  sp : ∀ a ∈ 𝔫, w522554 a
  diff : ∀ v ∈ S, ∀ v' ∈ S, w990159 v - w990159 v' ∈ w600514 (𝔫 : Set (v460876 g ℚ))
  least : ∀ 𝔪 : LieSubalgebra ℚ (v460876 g ℚ),
    (∀ v ∈ S, ∀ v' ∈ S, w990159 v - w990159 v' ∈ w600514 (𝔪 : Set (v460876 g ℚ))) → 𝔫 ≤ 𝔪
  normal : ∀ v ∈ S, v645707 (w990159 v) (w600514 (𝔫 : Set (v460876 g ℚ)))
  span : ∀ a ∈ 𝔫, w306318 ℚ Γ a
def v407895 {n : Type} [Fintype n] [DecidableEq n] [DecidableEq d] (c : (d → ℂ) → Matrix n n ℂ) (i : d)
    (w : d → ℂ) : Matrix n n ℂ := w069117 ℂ c w (Pi.single i 1) * (c w)⁻¹
end
def w225675 {n : Type} [Fintype n] (𝔥 : Submodule ℂ (Matrix n n ℂ)) : Set (Matrix n n ℂ) :=
  {b | ∀ a ∈ 𝔥, b * a - a * b ∈ 𝔥}
def w337852 {n : Type} [Fintype n] (𝔥 : Submodule ℂ (Matrix n n ℂ)) (T : Matrix n n ℂ → Matrix n n ℂ) : Prop :=
  ∀ (V : Submodule ℂ (Matrix n n ℂ)) (b : Matrix n n ℂ), (∀ a ∈ 𝔥, ∀ z ∈ V, a * z - z * a ∈ V) →
    (∀ a ∈ 𝔥, a * b - b * a ∈ V) → T b - b ∈ V
def w384056 {n : Type} [Fintype n] [DecidableEq n] (𝔥 : Submodule ℂ (Matrix n n ℂ)) : Set (Matrix n n ℂ) :=
  {c | c.det ≠ 0 ∧ w337852 𝔥 fun b => c * b * c⁻¹}

def w605634 {ι : Type} (α : ℂ → w541248 g) (y : ℂ → ι → ℂ) : Prop :=
  ∃ 𝔫 : LieSubalgebra ℚ (v460876 g ℚ), (∀ a ∈ 𝔫, w522554 a) ∧
    v645707 (w990159 (α 0)) (w600514 (𝔫 : Set (v460876 g ℚ))) ∧
    (∀ᶠ u in 𝓝 (0 : ℂ), w990159 (α u) - w990159 (α 0) ∈ w600514 (𝔫 : Set (v460876 g ℚ))) ∧
    ∃ s : Finset (w612121 g ⊕ ι), w531691 0 (fun u (i : s) => Sum.elim (α u) (y u) i.1) ∧
      Module.finrank ℝ ↥(w600514 (𝔫 : Set (v460876 g ℚ)) ⊓ pp (w990159 (α 0))) + 2 ≤ 2 * s.card

def w998285 : Prop :=
  ∀ (g : ℕ) (m : Type) [Fintype m] (U : w369767 g m) (α : ℂ → w541248 g) (C : w591428 U (α 0)), U.Ω ⊆ w624951 g →
    AnalyticAt ℂ α 0 → ¬ (∀ᶠ u in 𝓝 (0 : ℂ), α u = α 0) → w605634 α (fun u p => U.x (α u) (C.f p))
def w776300 : Prop :=
  ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (w052118 g d e))
    (Γ : Subgroup (w467740 g)), w925139 h S Γ → IsConnected S → ∀ (g' : ℕ) (X : w949109 S Γ g'),
      ∃ 𝔫, w351462 ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫
end w810138.w468798
