import Mathlib
import P.M65323
set_option autoImplicit false
noncomputable section
namespace w810138.w468798
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def w383021 : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (E : Type) [NormedAddCommGroup E] [NormedSpace 𝕜 E] (s : Set E),
  (∀ (l m n : Type) [Fintype m] (f : E → Matrix l m 𝕜) (f' : E → Matrix m n 𝕜), w906474 𝕜 f s → w906474 𝕜 f' s →
    w906474 𝕜 (fun x => f x * f' x) s ∧
      ∀ x ∈ s, ∀ v, w069117 𝕜 (fun y => f y * f' y) x v = w069117 𝕜 f x v * f' x + f x * w069117 𝕜 f' x v) ∧
  (∀ (m n : Type) (f : E → Matrix m n 𝕜), w906474 𝕜 f s → ∀ v, w906474 𝕜 (fun x => w069117 𝕜 f x v) s ∧
    ∀ x ∈ s, ∀ v', w069117 𝕜 (fun y => w069117 𝕜 f y v) x v' = w069117 𝕜 (fun y => w069117 𝕜 f y v') x v) ∧
  ∀ (n : Type) [Fintype n] [DecidableEq n] (f : E → Matrix n n 𝕜), w906474 𝕜 f s →
    AnalyticOnNhd 𝕜 (fun x => (f x).det) s ∧ w906474 𝕜 (fun x => (f x).adjugate) s ∧
      ((∀ x ∈ s, (f x).det ≠ 0) → w906474 𝕜 (fun x => (f x)⁻¹) s)
def w851666 : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (E : Type) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  (n : Type) [Fintype n] [DecidableEq n] (f : E → Matrix n n 𝕜) (x v : E), w906474 𝕜 f {x} → (f x).det ≠ 0 →
    w069117 𝕜 (fun y => (f y)⁻¹) x v = -((f x)⁻¹ * w069117 𝕜 f x v * (f x)⁻¹) ∧
    fderiv 𝕜 (fun y => (f y).det) x v = (f x).det * ((f x)⁻¹ * w069117 𝕜 f x v).trace
def w144152 : Prop := w383021 → w851666

def w585370 : Prop := ∀ (g : ℕ), ∀ τ ∈ w499241 g, w408147 τ (w473444 τ) ∧ w196211 (w473444 τ) ∧
  ∀ a : v460876 g ℝ, a.map ofReal * fromRows τ (1 : w300491 g) = 0 → a = 0
def w153466 : Prop := ∀ (g : ℕ), (∀ τ ∈ w499241 g, sym (w074208 τ) = τ) ∧ (∀ v : w541248 g, w074208 (sym v) = v ∧ (sym v).IsSymm) ∧
  (∀ v ∈ w624951 g, w177209 1 v = v) ∧ ∀ (γ : w467740 g), ∀ v ∈ w624951 g, (den γ.1 (sym v)).det ≠ 0 ∧ w177209 γ v ∈ w624951 g ∧
    w154094 ℂ γ * fromRows (sym v) (1 : w300491 g) = fromRows (sym (w177209 γ v)) (1 : w300491 g) * den γ.1 (sym v) ∧
    ∀ γ' : w467740 g, w177209 (γ' * γ) v = w177209 γ' (w177209 γ v)
def w490032 : Prop := ∀ (g : ℕ) (v : w541248 g), w177209 1 v = v ∧ ∀ γ : w467740 g, (den γ.1 (sym v)).det ≠ 0 →
  AnalyticAt ℂ (w177209 γ) v ∧ sym (w177209 γ v) = v089970 γ.1 (sym v) ∧
    w154094 ℂ γ * fromRows (sym v) (1 : w300491 g) = fromRows (sym (w177209 γ v)) (1 : w300491 g) * den γ.1 (sym v) ∧
    ∀ γ' : w467740 g, den (γ' * γ).1 (sym v) = den γ'.1 (sym (w177209 γ v)) * den γ.1 (sym v) ∧
      w177209 (γ' * γ) v = w177209 γ' (w177209 γ v)
def w648663 : Prop := w383021 → w490032
def w710860 : Prop := ∀ (g : ℕ), IsOpen (w624951 g) ∧ w906474 ℝ (w990159 (g := g)) (w624951 g) ∧
  ∀ γ : w467740 g, AnalyticOnNhd ℂ (w177209 γ) (w624951 g) ∧ ∀ v ∈ w624951 g, w990159 (w177209 γ v) = w919917 ℝ γ (w990159 v)
def w428749 : Prop := w383021 → w585370 → w153466 → w710860
def w507425 : Prop := ∀ (g : ℕ), ∀ v ∈ w624951 g, ∀ w : w541248 g,
  w069117 ℝ w990159 v (I • w) = -(w990159 v * w069117 ℝ w990159 v w) ∧ w069117 ℝ w990159 v w ∈ pp (w990159 v)
def w134850 : Prop := w383021 → w585370 → w710860 → w507425
def w522359 : Prop := ∀ (g : ℕ), ∃ R : w286859 g (w768082 g × w768082 g),
  (∀ γ (b : v460876 g ℤ), R.ρ γ *ᵥ (fun e => b e.1 e.2) = fun e => (γ.1 * b * (γ⁻¹).1) e.1 e.2) ∧
  ∀ a b : v460876 g ℝ, R.w832235 a *ᵥ (fun e => b e.1 e.2) = fun e => (a * b - b * a) e.1 e.2
def w980366 : Prop := w383021 → w585370 → w153466 → w710860 → w507425 → w522359
def w018692 : Prop := ∀ (g : ℕ) (p q : Type) [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
  (R : w286859 g p), ∃ R' : w286859 g (p × q), (∀ γ, R'.ρ γ = blockDiagonal fun _ => R.ρ γ) ∧
    ∀ a, R'.w832235 a = blockDiagonal fun _ => R.w832235 a

def w314679 {p r : Type} [Fintype p] [Fintype r] [DecidableEq r] (H : Matrix p p ℝ) (B : Matrix p r ℝ) :
    Matrix p p ℝ := B * (Bᵀ * H * B)⁻¹ * Bᵀ * H
def w544925 {p r : Type} [Fintype p] [Fintype r] [DecidableEq r] (H : Matrix p p ℝ) (B : Matrix p r ℝ) : ℝ :=
  Real.log (Bᵀ * H * B).det
def w964236 : Prop := ∀ (p r : Type) [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r]
  (H A : Matrix p p ℝ) (B : Matrix p r ℝ), H.PosDef → (H * A).IsSymm → Function.Injective B.mulVec →
    0 ≤ (w314679 H B * A * (1 - w314679 H B) * A).trace ∧
    ((w314679 H B * A * (1 - w314679 H B) * A).trace = 0 → ∃ C : Matrix r r ℝ, A * B = B * C)
def v575289 : Prop := ∀ (p r : Type) [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r]
  (H K : ℂ → Matrix p p ℝ) (B : Matrix p r ℝ) (u0 : ℂ), w906474 ℝ H {u0} → w906474 ℝ K {u0} →
    (∀ᶠ u in 𝓝 u0, (H u).PosDef ∧ ∀ w : ℂ, w069117 ℝ H u w = H u * w069117 ℝ K u (I * w)) →
    Function.Injective B.mulVec → 0 ≤ w183201 (fun u => w544925 (H u) B) u0 ∧
    (w183201 (fun u => w544925 (H u) B) u0 = 0 → ∃ C : Matrix r r ℝ, w069117 ℝ K u0 1 * B = B * C)
def w423534 : Prop := w383021 → w851666 → w964236 → v575289
def w849272 : Prop := (∀ (f : ℂ → ℝ) (u : ℂ), AnalyticAt ℝ f u → IsLocalMax f u → w183201 f u ≤ 0) ∧
  (∀ (f f' : ℂ → ℝ) (c : ℝ) (u : ℂ), AnalyticAt ℝ f u → AnalyticAt ℝ f' u →
    w183201 (fun z => f z + c * f' z) u = w183201 f u + c * w183201 f' u) ∧
  ∀ a u : ℂ, u ≠ a → AnalyticAt ℝ (fun t => Real.log ‖t - a‖) u ∧ w183201 (fun t => Real.log ‖t - a‖) u = 0 ∧
    AnalyticAt ℝ (fun t => (‖t - a‖ ^ 2)⁻¹) u ∧ 0 < w183201 (fun t => (‖t - a‖ ^ 2)⁻¹) u
def v952115 : Prop := ∀ (S : Finset ℂ) (ψ : ℂ → ℝ),
  (∀ t0, t0 ∉ S → ∃ r > 0, ∃ 𝓕 : Set (ℂ → ℝ), 𝓕.Finite ∧
    (∀ f ∈ 𝓕, ∀ t ∈ ball t0 r, AnalyticAt ℝ f t ∧ 0 ≤ w183201 f t ∧ f t ≤ ψ t) ∧
    ∀ t ∈ ball t0 r, ∃ f ∈ 𝓕, f t = ψ t) →
  (∀ a ∈ S, ∀ ε > 0, ∀ᶠ t in 𝓝[≠] a, ψ t ≤ ε * -Real.log ‖t - a‖) →
  (∀ ε > 0, ∀ᶠ t in Bornology.cobounded ℂ, ψ t ≤ ε * Real.log ‖t‖) →
  ∀ t, t ∉ S → ∀ t', t' ∉ S → ψ t = ψ t'
def w285108 : Prop := w849272 → v952115
def w946119 : Prop := ∀ f : ℂ → ℂ, DifferentiableOn ℂ f v017302 → Set.MapsTo f v017302 v017302 → ∀ u ∈ v017302,
  (f I).im / w927159 u ≤ (f u).im ∧ ‖f u - (starRingEnd ℂ) (f I)‖ ≤ w927159 u * (f I).im
def w513889 : Prop := ∀ (g : ℕ), ∀ v0 ∈ w624951 g, ∃ C : ℝ, ∀ β : ℂ → w541248 g, AnalyticOnNhd ℂ β v017302 →
  Set.MapsTo β v017302 (w624951 g) → β I = v0 → ∀ u ∈ v017302, ∀ i j, |w990159 (β u) i j| ≤ C * w927159 u ^ 3
def w962431 : Prop := w946119 → w513889

def v458626 : Prop := ∀ (d : Type) [Fintype d] (P : Polynomial (MvPolynomial d ℂ)) (w579066 : d → ℂ) (w253539 : ℂ),
  w634623 P w579066 w253539 = 0 → w634623 (Polynomial.derivative P) w579066 w253539 ≠ 0 → ∃ y : (d → ℂ) → ℂ, AnalyticAt ℂ y w579066 ∧
    y w579066 = w253539 ∧ (∀ᶠ w in 𝓝 w579066, w634623 P w (y w) = 0) ∧ ∀ᶠ q in 𝓝 (w579066, w253539), w634623 P q.1 q.2 = 0 → q.2 = y q.1
def w218678 : Prop := ∀ (κ : Type) [Fintype κ] (φ : (κ → ℂ) → κ → ℂ) (v : κ → ℂ), AnalyticAt ℂ φ v →
  Function.Injective (fderiv ℂ φ v) → ∃ ψ : (κ → ℂ) → κ → ℂ, AnalyticAt ℂ ψ (φ v) ∧
    (∀ᶠ y in 𝓝 v, ψ (φ y) = y) ∧ ∀ᶠ z in 𝓝 (φ v), φ (ψ z) = z
def w950737 : Prop := ∀ (g : ℕ) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : w369767 g m)
  (Q : w273579 d (m ⊕ e)) (w579066 : d → ℂ) (q0 : v996760 g e), w897359 U Q w579066 q0 → ∃ σ : (d → ℂ) → v996760 g e,
    AnalyticAt ℂ σ w579066 ∧ σ w579066 = q0 ∧ ∀ᶠ p in 𝓝 (w579066, q0), w897359 U Q p.1 p.2 → p.2 = σ p.1
def w223608 : Prop := v458626 → w218678 → w950737
def w350070 : Prop := ∀ (g : ℕ) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : w369767 g m)
  (Q : w273579 d (m ⊕ e)) (w579066 : d → ℂ), MvPolynomial.eval w579066 Q.h ≠ 0 → ∃ K : Set (v996760 g e), IsCompact K ∧
    (∀ q ∈ K, q.1 ∈ U.Ω) ∧ ∀ᶠ w in 𝓝 w579066, ∀ q, w897359 U Q w q → ∃ γ ∈ U.Γ, w468274 γ q ∈ K
def w121584 : Prop := ∀ (g : ℕ) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : w369767 g m)
  (Q : w273579 d (m ⊕ e)) (w579066 : d → ℂ), MvPolynomial.eval w579066 Q.h ≠ 0 → ∃ r > 0,
    ∃ 𝓑 : Set (((d → ℂ) → v996760 g e) × Set (v996760 g e)), 𝓑.Finite ∧
      (∀ w ∈ ball w579066 r, MvPolynomial.eval w Q.h ≠ 0) ∧
      (∀ b ∈ 𝓑, AnalyticOnNhd ℂ b.1 (ball w579066 r) ∧ IsOpen b.2 ∧
        ∀ w ∈ ball w579066 r, (b.1 w).1 ∈ U.Ω ∧ ∀ q ∈ b.2, w897359 U Q w q → q = b.1 w) ∧
      ∀ w ∈ ball w579066 r, ∀ q, w897359 U Q w q → ∃ γ ∈ U.Γ, ∃ b ∈ 𝓑, w468274 γ q ∈ b.2
def w016923 : Prop := w950737 → w350070 → w121584
def v739701 : Prop := ∀ (g : ℕ) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : w369767 g m)
  (Q : w273579 d (m ⊕ e)), w925139 Q.h (w364208 U Q) U.Γ
def w011384 : Prop := w490032 → w950737 → w121584 → v739701
def w183544 : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial d ℂ), h ≠ 0 →
  IsConnected {w : d → ℂ | MvPolynomial.eval w h ≠ 0}
def w817818 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (w052118 g d e)) (Γ : Subgroup (w467740 g)), w925139 h S Γ → ∀ p ∈ S,
    ∃ w543939 ≤ Γ, w925139 h (connectedComponentIn S p) w543939
def w512401 : Prop := w490032 → w817818
def w106873 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (w052118 g d e)) (Γ : Subgroup (w467740 g)), w925139 h S Γ → S.Nonempty →
    ∀ w, MvPolynomial.eval w h ≠ 0 → ∃ q, (w, q) ∈ S
def w526327 : Prop := w183544 → w106873
def w980996 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (w052118 g d e)) (Γ : Subgroup (w467740 g)), w925139 h S Γ → IsPreconnected S → ∀ F : w052118 g d e → ℂ,
    (∀ p ∈ S, AnalyticAt ℝ F p) →
    (∃ w579066 σ, ContinuousAt σ w579066 ∧ ∀ᶠ w in 𝓝 w579066, (w, σ w) ∈ S ∧ F (w, σ w) = 0) → ∀ p ∈ S, F p = 0
def w651484 : Prop := w490032 → w980996
def w451262 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (w052118 g d e)) (Γ : Subgroup (w467740 g)), w925139 h S Γ →
    IsCoveringMapOn (fun p : S => p.1.1) {w | MvPolynomial.eval w h ≠ 0}
def w693615 : Prop := w490032 → w451262
def w526187 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (w052118 g d e)) (Γ : Subgroup (w467740 g)), w925139 h S Γ → ∀ f : ℂ → d → ℂ, AnalyticOnNhd ℂ f v017302 →
    (∀ u ∈ v017302, MvPolynomial.eval (f u) h ≠ 0) → ∀ u0 ∈ v017302, ∀ q, (f u0, q) ∈ S →
      ∃ β : ℂ → v996760 g e, AnalyticOnNhd ℂ β v017302 ∧ β u0 = q ∧ ∀ u ∈ v017302, (f u, β u) ∈ S
def w673058 : Prop := w490032 → w451262 → w526187
end w810138.w468798
