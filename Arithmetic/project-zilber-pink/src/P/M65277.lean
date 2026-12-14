import Mathlib
import P.M88794
set_option autoImplicit false
noncomputable section
namespace w810138.w468798
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def w804539 {E d : Type} (D : Set E) (a : E → d → ℂ) : Prop :=
  ∀ P : MvPolynomial d ℂ, (∀ w ∈ D, MvPolynomial.eval (a w) P = 0) → P = 0
structure w309090 {d : Type} [Fintype d] (a : ℂ → d → ℂ) (Δ : Set ℂ) (D : Set (d → ℂ)) : Prop where
  w575932 : IsOpen D
  conv : Convex ℝ D
  isOpen : IsOpen Δ
  ne : Δ.Nonempty
  w464246 : AnalyticOnNhd ℂ a Δ
  maps : Set.MapsTo a Δ D
  ind : ∀ u ∈ Δ, w531691 u a
def w598045 {n : Type} [Fintype n] (𝔥 : Submodule ℂ (Matrix n n ℂ)) : Prop := ∀ a ∈ 𝔥, ∀ b ∈ 𝔥, a * b - b * a ∈ 𝔥
section
variable {g : ℕ} {m d1 d2 : Type} [Fintype m] [Fintype d1] [Fintype d2] {U : w369767 g m} {v1 : w541248 g}
def w591428.G (C : w591428 U v1) (v : w541248 g) : v460876 g ℂ := (C.μ v)⁻¹ • C.w517287 v
structure v930451 (C : w591428 U v1) (α : ℂ → w541248 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) : Prop where
  pos : 0 < ρ
  w408794 : AnalyticOnNhd ℂ α (ball 0 ρ)
  mem : Set.MapsTo α (ball 0 ρ) C.W
  w513605 : AnalyticOnNhd ℂ a (ball 0 ρ)
  ind : w804539 (ball 0 ρ) a
  ne : Nonempty d1
  w978944 : ∀ p, w073487 (ball 0 ρ) (fun u i => a u (.inl i)) (fun u => α u p)
  w846424 : ∀ j, w073487 (ball 0 ρ) (fun u i => a u (.inl i)) (fun u => U.x (α u) j)
  w944036 : ∀ i j, w073487 (ball 0 ρ) a (fun u => C.G (α u) i j)
structure v375591 (C : w591428 U v1) (α : ℂ → w541248 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) where
  Δ : Set ℂ
  D : Set (d1 ⊕ d2 → ℂ)
  Q : w273579 (d1 ⊕ d2) (m ⊕ w768082 g × w768082 g)
  σ : (d1 ⊕ d2 → ℂ) → w541248 g
  ξ : (d1 ⊕ d2 → ℂ) → m → ℂ
  w656176 : (d1 ⊕ d2 → ℂ) → v460876 g ℂ
  w754461 : w309090 a Δ D
  sub : Δ ⊆ ball 0 ρ
  w754151 : ∀ u ∈ Δ, ∃ i, deriv (fun t => a t (.inl i)) u ≠ 0
  w484214 : AnalyticOnNhd ℂ σ D
  w004171 : AnalyticOnNhd ℂ ξ D
  w779332 : w906474 ℂ w656176 D
  w395416 : ∀ p, w305501 D fun w => σ w p
  w228561 : ∀ w ∈ D, MvPolynomial.eval w Q.h ≠ 0 ∧
    ∀ j, w634623 (Q.P j) w (Sum.elim (ξ w) (fun e : w768082 g × w768082 g => w656176 w e.1 e.2) j) = 0
  val : ∀ u ∈ Δ, σ (a u) = α u ∧ ξ (a u) = U.x (α u) ∧ w656176 (a u) = C.G (α u)
structure w289150 (C : w591428 U v1) (α : ℂ → w541248 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) extends v375591 C α ρ a where
  s : (d1 ⊕ d2 → ℂ) → w541248 g
  w548328 : AnalyticOnNhd ℂ s D
  w086263 : ∀ w ∈ D, s w ∈ C.W ∧ (w656176 w).det ≠ 0 ∧ ∀ p, U.x (s w) (C.f p) = ξ w (C.f p)
  w479701 : ∀ u ∈ Δ, s (a u) = α u
def w289150.c {C : w591428 U v1} {α : ℂ → w541248 g} {ρ : ℝ} {a : ℂ → d1 ⊕ d2 → ℂ} (X : w289150 C α ρ a)
    (w : d1 ⊕ d2 → ℂ) : v460876 g ℂ := X.w656176 w * (C.G (X.s w))⁻¹
end

def w314287 : Prop := ∀ (E d : Type) (D : Set E) (a : E → d → ℂ),
  (∀ (κ : Type) (φ : E → κ → ℂ) (R : MvPolynomial κ ℂ), (∀ k, w073487 D a fun w => φ w k) →
    w073487 D a fun w => MvPolynomial.eval (φ w) R) ∧
  (∀ R : MvPolynomial d ℂ, w073487 D a fun w => MvPolynomial.eval (a w) R) ∧
  (∀ φ ψ, w073487 D a φ → w073487 D a ψ → w073487 D a (fun w => φ w + ψ w) ∧ w073487 D a (fun w => φ w * ψ w)) ∧
  (∀ φ, w073487 D a φ → (∀ w ∈ D, φ w ≠ 0) → w073487 D a fun w => (φ w)⁻¹) ∧
  (∀ φ (h : MvPolynomial d ℂ), h ≠ 0 → w073487 D a (fun w => MvPolynomial.eval (a w) h * φ w) → w073487 D a φ) ∧
  ∀ (κ : Type) (ξ : E → κ → ℂ) (φ : E → ℂ) (R : Polynomial (MvPolynomial κ ℂ)), (∀ k, w073487 D a fun w => ξ w k) →
    w073487 D a φ → w073487 D a fun w => w634623 R (ξ w) (φ w)
def w966260 : Prop := ∀ (d : Type) [Fintype d],
  (∀ (D : Set (d → ℂ)) (δ : (d → ℂ) → ℂ) (a : ℂ → d → ℂ) (u0 : ℂ), IsOpen D → IsPreconnected D →
    AnalyticOnNhd ℂ δ D → w305501 D δ → w531691 u0 a → (∀ᶠ u in 𝓝 u0, a u ∈ D ∧ δ (a u) = 0) → ∀ w ∈ D, δ w = 0) ∧
  ∀ (Δ : Set ℂ) (a : ℂ → d → ℂ), IsPreconnected Δ → AnalyticOnNhd ℂ a Δ → w804539 Δ a → ∀ u ∈ Δ, w531691 u a
def w021813 : Prop := ∀ (κ : Type) [Fintype κ] (W T : Set (κ → ℂ)) (x : (κ → ℂ) → κ → ℂ) (φ : (κ → ℂ) → ℂ),
  IsOpen W → AnalyticOnNhd ℂ x W → (∀ v ∈ W, Function.Injective (fderiv ℂ x v)) → ContinuousOn φ W →
    w073487 W x φ → T ⊆ W → T.Nonempty → ∃ R : Polynomial (MvPolynomial κ ℂ),
      (∃ v ∈ T, R.map (MvPolynomial.eval (x v)) ≠ 0) ∧ ∀ v ∈ T, w634623 R (x v) (φ v) = 0
def w058748 : Prop := w218678 → w021813
def w223579 : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (d κ : Type) (D : Set E)
  (a : E → d → ℂ) (ξ : E → κ → ℂ) (φ : E → ℂ) (R : Polynomial (MvPolynomial κ ℂ)), IsOpen D → IsPreconnected D →
    (∀ i, AnalyticOnNhd ℂ (fun w => a w i) D) → (∀ k, AnalyticOnNhd ℂ (fun w => ξ w k) D ∧ w073487 D a fun w => ξ w k) →
    (∃ w ∈ D, R.map (MvPolynomial.eval (ξ w)) ≠ 0) → (∀ w ∈ D, w634623 R (ξ w) (φ w) = 0) → w073487 D a φ
def w773286 : Prop := w314287 → w223579
def w971535 : Prop := ∀ (E ι : Type) [Fintype ι] (D : Set E) (f : E → ι → ℂ),
  (D.Nonempty → ∃ s : Finset ι, w804539 D (fun w (i : s) => f w i.1) ∧
    ∀ j, w073487 D (fun w (i : s) => f w i.1) fun w => f w j) ∧
  ∀ (d : Type) (a : E → d → ℂ), w804539 D a → ∃ s : Finset ι,
    w804539 D (fun w => Sum.elim (a w) fun i : s => f w i.1) ∧
      ∀ j, w073487 D (fun w => Sum.elim (a w) fun i : s => f w i.1) fun w => f w j
def w006284 : Prop := ∀ (d ι : Type) [Fintype ι] (P : ι → Polynomial (MvPolynomial d ℂ)), (∀ j, P j ≠ 0) →
  ∃ Q : w273579 d ι, ∀ j, ∃ n, 0 < n ∧ P j ∣ Q.P j ^ n
def w677466 : Prop := (∀ (d : Type) [Fintype d] (D : Set (d → ℂ)) (φ : (d → ℂ) → ℂ) (z : d → ℂ), IsOpen D →
    AnalyticOnNhd ℂ φ D → w305501 D φ → w305501 D fun w => fderiv ℂ φ w z) ∧
  ∀ (d1 d2 : Type) [Fintype d1] [Fintype d2] (D : Set (d1 ⊕ d2 → ℂ)) (φ : (d1 ⊕ d2 → ℂ) → ℂ), IsOpen D →
    AnalyticOnNhd ℂ φ D → w073487 D (fun w i => w (.inl i)) φ →
      ∀ w ∈ D, ∀ z : d1 ⊕ d2 → ℂ, (∀ i, z (.inl i) = 0) → fderiv ℂ φ w z = 0
def w501810 : Prop := w314287 → w006284 → w677466
def w502376 : Prop := ∀ (g : ℕ) (m : Type) [Fintype m] (U : w369767 g m) (α : ℂ → w541248 g) (C : w591428 U (α 0)),
  AnalyticAt ℂ α 0 → ¬ (∀ᶠ u in 𝓝 (0 : ℂ), α u = α 0) →
    ∃ (s : Finset (w612121 g ⊕ w612121 g)) (t : Finset (w768082 g × w768082 g)) (ρ : ℝ) (a : ℂ → s ⊕ t → ℂ), v930451 C α ρ a ∧
      w531691 0 fun u (i : s) => Sum.elim (α u) (fun p => U.x (α u) (C.f p)) i.1
def w868029 : Prop := w966260 → w021813 → w223579 → w971535 → w502376
def w447469 : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : w369767 g m) (v1 : w541248 g)
  (C : w591428 U v1) (α : ℂ → w541248 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), v930451 C α ρ a → Nonempty (v375591 C α ρ a)
def w735134 : Prop := v458626 → w966260 → w006284 → w447469
def w518247 : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : w369767 g m) (v1 : w541248 g)
  (C : w591428 U v1) (α : ℂ → w541248 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), v930451 C α ρ a → v375591 C α ρ a → Nonempty (w289150 C α ρ a)
def w813478 : Prop := w383021 → w218678 → w518247
def w065105 : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : w369767 g m) (v1 : w541248 g)
  (C : w591428 U v1) (α : ℂ → w541248 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), v930451 C α ρ a → ∀ X : w289150 C α ρ a, ∀ w ∈ X.D,
    U.x (X.s w) = X.ξ w ∧ (X.w656176 w).toBlocks₁₂ = sym (X.σ w) * (X.w656176 w).toBlocks₂₂ ∧
    ∀ z : d1 ⊕ d2 → ℂ, (∀ i, z (.inl i) = 0) → fderiv ℂ X.σ w z = 0 ∧ fderiv ℂ X.s w z = 0
def w227278 : Prop := w314287 → w966260 → w021813 → w223579 → w677466 → w065105
def w927262 : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] [DecidableEq d1] [DecidableEq d2]
  (U : w369767 g m) (v1 : w541248 g) (C : w591428 U v1) (α : ℂ → w541248 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) (X : w289150 C α ρ a),
    w906474 ℂ X.c X.D ∧ (∀ w ∈ X.D, (X.c w).det ≠ 0) ∧ (∀ u ∈ X.Δ, X.c (a u) = 1) ∧
    (∀ i p q, w305501 X.D fun w => v407895 X.c i w p q) ∧ ∀ w ∈ X.D, ∀ i, fderiv ℂ X.s w (Pi.single i 1) = 0 →
      v407895 X.c i w = w069117 ℂ X.w656176 w (Pi.single i 1) * (X.w656176 w)⁻¹
def w047983 : Prop := w383021 → w851666 → w314287 → w021813 → w223579 → w677466 → w927262
end w810138.w468798
