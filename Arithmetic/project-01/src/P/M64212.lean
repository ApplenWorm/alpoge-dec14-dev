import Mathlib
import P.M65277
set_option autoImplicit false
noncomputable section
namespace w810138.w468798
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def w858269 : Prop := ∀ (κ : Type) [Fintype κ] (y : ℂ → κ → ℂ) (A : ℂ → κ → κ → ℂ) (t0 : ℂ),
  (∀ k, AnalyticAt ℂ (fun t => y t k) t0) → (∀ k l, AnalyticAt ℂ (fun t => A t k l) t0) →
    (∀ᶠ t in 𝓝 t0, ∀ k, deriv (fun s => y s k) t = ∑ l, A t k l * y t l) → y t0 = 0 → ∀ᶠ t in 𝓝 t0, y t = 0
def w494149 : Prop := ∀ (d n : Type) [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n]
  (c : (d → ℂ) → Matrix n n ℂ) (D : Set (d → ℂ)), IsOpen D → w906474 ℂ c D → (∀ w ∈ D, (c w).det ≠ 0) →
    (∀ i, w906474 ℂ (v407895 c i) D) ∧
    (∀ w ∈ D, ∀ i j, w069117 ℂ (v407895 c j) w (Pi.single i 1) - w069117 ℂ (v407895 c i) w (Pi.single j 1) =
      v407895 c i w * v407895 c j w - v407895 c j w * v407895 c i w) ∧
    ∀ (a : ℂ → d → ℂ) (u : ℂ), AnalyticAt ℂ a u → a u ∈ D →
      w069117 ℂ (fun t => c (a t)) u 1 = (∑ i, deriv (fun t => a t i) u • v407895 c i (a u)) * c (a u)
def w700516 : Prop := w383021 → w851666 → w494149
def w371885 : Prop := ∀ (d n : Type) [Fintype d] [Fintype n] (ω : d → (d → ℂ) → Matrix n n ℂ) (a : ℂ → d → ℂ)
  (Δ : Set ℂ) (D : Set (d → ℂ)), w309090 a Δ D → (∀ i, w906474 ℂ (ω i) D) → (∀ i p q, w305501 D fun w => ω i w p q) →
    ∃ w780697 ∈ Δ, ∃ (K : Finset d) (μ : d → K → (d → ℂ) → ℂ), (∀ i k, AnalyticAt ℂ (μ i k) (a w780697)) ∧
      ∀ᶠ w in 𝓝 (a w780697), LinearIndependent ℂ (fun k : K => ω k.1 w) ∧ ∀ i, ω i w = ∑ k, μ i k w • ω k.1 w
def w460508 : Prop := w383021 → w314287 → w966260 → w371885
def w888116 : Prop := ∀ (d n : Type) [Fintype d] [DecidableEq d] [Fintype n] (ω : d → (d → ℂ) → Matrix n n ℂ)
  (a : ℂ → d → ℂ) (w780697 : ℂ) (K : Finset d) (μ : d → K → (d → ℂ) → ℂ), AnalyticAt ℂ a w780697 →
    (∀ i, w906474 ℂ (ω i) {a w780697}) → (∀ i k, AnalyticAt ℂ (μ i k) (a w780697)) →
    (∀ᶠ w in 𝓝 (a w780697), LinearIndependent ℂ (fun k : K => ω k.1 w) ∧ ∀ i, ω i w = ∑ k, μ i k w • ω k.1 w) →
    (∀ᶠ u in 𝓝 w780697, ∑ i, deriv (fun t => a t i) u • ω i (a u) = 0 ∧ ∀ j, ∑ i, deriv (fun t => a t i) u •
      (w069117 ℂ (ω j) (a u) (Pi.single i 1) - w069117 ℂ (ω i) (a u) (Pi.single j 1)) = 0) →
    ∀ᶠ u in 𝓝 w780697, ∀ j, ω j (a u) ∈ Submodule.span ℂ (Set.range fun i => ω i (a w780697))
def w215268 : Prop := w858269 → w888116
def w971503 : Prop := ∀ (d n : Type) [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n]
  (c : (d → ℂ) → Matrix n n ℂ) (a : ℂ → d → ℂ) (Δ : Set ℂ) (D : Set (d → ℂ)), w309090 a Δ D → w906474 ℂ c D →
    (∀ w ∈ D, (c w).det ≠ 0) → (∀ u ∈ Δ, c (a u) = 1) → (∀ i p q, w305501 D fun w => v407895 c i w p q) →
    ∃ w780697 ∈ Δ, ∑ i, deriv (fun t => a t i) w780697 • v407895 c i (a w780697) = 0 ∧
      w598045 (Submodule.span ℂ (Set.range fun i => v407895 c i (a w780697))) ∧
      ∀ w ∈ D, ∀ j, v407895 c j w ∈ Submodule.span ℂ (Set.range fun i => v407895 c i (a w780697))
def w259339 : Prop := w314287 → w966260 → w494149 → w371885 → w888116 → w971503
def w643057 : Prop := ∀ (d n : Type) [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n]
  (c : (d → ℂ) → Matrix n n ℂ) (D : Set (d → ℂ)) (𝔥 : Submodule ℂ (Matrix n n ℂ)), IsOpen D → Convex ℝ D →
    w906474 ℂ c D → (∀ w ∈ D, (c w).det ≠ 0) → (∀ w ∈ D, ∀ j, v407895 c j w ∈ 𝔥) →
    (∃ w247127 ∈ D, c w247127 = 1) → ∀ w ∈ D, c w ∈ w384056 𝔥
def w787202 : Prop := w383021 → w851666 → w858269 → w494149 → w643057
def w827510 : Prop := ∀ (g : ℕ) (d : Type) [Fintype d] (w656176 : (d → ℂ) → v460876 g ℂ) (σ : (d → ℂ) → w541248 g) (w z : d → ℂ),
  w906474 ℂ w656176 {w} → AnalyticAt ℂ σ w → (∀ᶠ y in 𝓝 w, (w656176 y).toBlocks₁₂ = sym (σ y) * (w656176 y).toBlocks₂₂) →
    (w656176 w).det ≠ 0 → fderiv ℂ σ w z = 0 → ev (sym (σ w)) (w069117 ℂ w656176 w z * (w656176 w)⁻¹) = 0
def w759328 : Prop := w383021 → w827510
def w525363 : Prop := ∀ (g : ℕ) (d1 d2 : Type) [Fintype d1] [Fintype d2] (τ : w300491 g) (ω : d1 ⊕ d2 → v460876 g ℂ)
  (t : d1 ⊕ d2 → ℂ), (∀ i, ev τ (ω (.inr i)) = 0) → ∑ i, t i • ω i = 0 → (∃ i, t (.inl i) ≠ 0) →
    ∃ E : Submodule ℂ (w300491 g), Module.finrank ℂ E + 1 ≤ Fintype.card d1 ∧
      ∀ b ∈ Submodule.span ℂ (Set.range ω), ev τ b ∈ E
def v999912 : Prop := ∀ (g : ℕ) (m d : Type) [Fintype m] [Fintype d] (U : w369767 g m) (v1 : w541248 g) (C : w591428 U v1)
  (h : MvPolynomial d ℂ) (S : Set (w052118 g d (w768082 g × w768082 g))) (Γ : Subgroup (w467740 g)) (𝔥 : Submodule ℂ (v460876 g ℂ))
  (s : (d → ℂ) → w541248 g) (w656176 : (d → ℂ) → v460876 g ℂ) (w579066 : d → ℂ), w925139 h S Γ → IsPreconnected S → Γ ≤ U.Γ →
    (∀ p ∈ S, p.2.1 ∈ U.Ω) → ContinuousAt s w579066 → w906474 ℂ w656176 {w579066} → w656176 w579066 = C.G (s w579066) →
    (∀ᶠ w in 𝓝 w579066, (w, s w, fun e : w768082 g × w768082 g => w656176 w e.1 e.2) ∈ S ∧ s w ∈ C.W ∧ w656176 w * (C.G (s w))⁻¹ ∈ w384056 𝔥) →
    ∀ γ ∈ Γ, w337852 𝔥 (w919917 ℂ γ)
def w737235 : Prop := w383021 → w980996 → v999912
def w074002 : Prop := ∀ (g : ℕ) (Γ : Subgroup (w467740 g)) (𝔥 : Submodule ℂ (v460876 g ℂ)) (N : Set (v460876 g ℚ)), w598045 𝔥 →
  (∀ γ ∈ Γ, ∀ b ∈ w225675 𝔥, w919917 ℂ γ b - b ∈ 𝔥) → (∀ a ∈ N, w306318 ℂ Γ a) →
    ∀ z ∈ w162415 (w600514 N : Set (v460876 g ℝ)), z.map ofReal ∈ 𝔥
def w561525 : Prop := ∀ (g : ℕ) (α : ℂ → w541248 g) (Δ : Set ℂ) (L : Submodule ℝ (v460876 g ℝ)), IsPreconnected Δ →
  AnalyticOnNhd ℂ α Δ → Set.MapsTo α Δ (w624951 g) → ∀ w780697 ∈ Δ, v645707 (w990159 (α w780697)) L →
    (∀ a ∈ L, ∀ b ∈ L, a * b - b * a ∈ L) → (∀ᶠ u in 𝓝 w780697, w990159 (α u) - w990159 (α w780697) ∈ L) →
    ∀ u ∈ Δ, v645707 (w990159 (α u)) L ∧ w990159 (α u) - w990159 (α w780697) ∈ L ∧
      Module.finrank ℝ ↥(L ⊓ pp (w990159 (α u))) = Module.finrank ℝ ↥(L ⊓ pp (w990159 (α w780697)))
def w502543 : Prop := w585370 → w710860 → w495294 → w561525
def w811879 : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] [DecidableEq d1]
  [DecidableEq d2] (U : w369767 g m) (v1 : w541248 g) (C : w591428 U v1) (α : ℂ → w541248 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ),
    v930451 C α ρ a → ∀ X : w289150 C α ρ a, ∃ w780697 ∈ X.Δ, ∃ (S : Set (w052118 g (d1 ⊕ d2) (w768082 g × w768082 g)))
      (Γ : Subgroup (w467740 g)) (𝔥 : Submodule ℂ (v460876 g ℂ)) (E : Submodule ℂ (w300491 g)),
      Γ ≤ U.Γ ∧ w925139 X.Q.h S Γ ∧ IsConnected S ∧ (∀ p ∈ S, p.2.1 ∈ U.Ω) ∧
      (∀ w ∈ X.D, (w, X.s w, fun e : w768082 g × w768082 g => X.w656176 w e.1 e.2) ∈ S ∧ ∀ j, v407895 X.c j w ∈ 𝔥) ∧
      𝔥 = Submodule.span ℂ (Set.range fun i => v407895 X.c i (a w780697)) ∧ w598045 𝔥 ∧ (∀ γ ∈ Γ, w337852 𝔥 (w919917 ℂ γ)) ∧
      Module.finrank ℂ E + 1 ≤ Fintype.card d1 ∧ ∀ b ∈ 𝔥, ev (sym (α w780697)) b ∈ E
def w170018 : Prop := v739701 → w817818 → w065105 → w927262 → w971503 → w643057 → w827510 → w525363 → v999912 → w811879
def w276988 : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : w369767 g m) (v1 : w541248 g)
  (C : w591428 U v1) (α : ℂ → w541248 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), U.Ω ⊆ w624951 g → v930451 C α ρ a → w289150 C α ρ a →
    ∃ w780697 ∈ ball (0 : ℂ) ρ, ∃ 𝔫 : LieSubalgebra ℚ (v460876 g ℚ), (∀ b ∈ 𝔫, w522554 b) ∧
      v645707 (w990159 (α w780697)) (w600514 (𝔫 : Set (v460876 g ℚ))) ∧
      (∀ᶠ u in 𝓝 w780697, w990159 (α u) - w990159 (α w780697) ∈ w600514 (𝔫 : Set (v460876 g ℚ))) ∧
      Module.finrank ℝ ↥(w600514 (𝔫 : Set (v460876 g ℚ)) ⊓ pp (w990159 (α w780697))) + 2 ≤ 2 * Fintype.card d1
def w178010 : Prop := w585370 → w811879 → w776300 → w455217 → w709517 → w800264 → w380645 → w074002 → w276988
def w454248 : Prop := w709517 → w502376 → w447469 → w518247 → w561525 → w276988 → w998285

theorem w336277 (mon : w776300) (u1 : w383021) (w780697 : w144152) (w630743 : w585370) (w367541 : w153466) (w345179 : w648663) (w030712 : w428749) (c0 : v458626) (w305341 : w218678)
    (w924976 : w223608) (w243723 : w350070) (w191430 : w016923) (c1 : w011384) (w712515 : w512401) (w519286 : w651484) (w350338 : w455217) (w896944 : w709517)
    (a3 : w800264) (w433867 : w495294) (w815693 : w645978) (n0 : w314287) (n1 : w966260) (w261273 : w058748) (w200324 : w773286) (w711191 : w971535)
    (w958031 : w006284) (w809400 : w501810) (w888237 : w868029) (w345313 : w735134) (w953975 : w813478) (w393428 : w227278) (w892391 : w047983) (w277002 : w858269)
    (w008580 : w700516) (w356593 : w460508) (w919064 : w215268) (w747348 : w259339) (w583709 : w787202) (w615340 : w759328) (w744023 : w525363)
    (t1 : w737235) (t2 : w074002) (w823203 : w502543) (core : w170018) (w748634 : w178010) (w584494 : w454248) : w998285 :=
  have w294640 := w030712 u1 w630743 w367541
  have a' := w924976 c0 w305341
  have w173738 := w261273 w305341
  have nb := w200324 n0
  have w567790 := w809400 n0 w958031
  have w925231 := w008580 u1 (w780697 u1)
  w584494 w896944 (w888237 n1 w173738 nb w711191) (w345313 c0 n1 w958031) (w953975 u1 w305341) (w823203 w630743 w294640 w433867)
    (w748634 w630743 (core (c1 (w345179 u1) a' (w191430 a' w243723)) (w712515 (w345179 u1)) (w393428 n0 n1 w173738 nb w567790)
      (w892391 u1 (w780697 u1) n0 w173738 nb w567790) (w747348 n0 n1 w925231 (w356593 u1 n0 n1) (w919064 w277002)) (w583709 u1 (w780697 u1) w277002 w925231) (w615340 u1) w744023
      (t1 u1 (w519286 (w345179 u1)))) mon w350338 w896944 a3 (w815693 w630743) t2)
end w810138.w468798
