import Mathlib
import P.M16059

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w160848.K

open Metric Set Module

noncomputable section

structure w151962 (X : Type) where
  U : Set X
  G : Set (X → ℝ)

inductive w704041 {X : Type} (C : w151962 X) : ℕ → (X → ℝ) → Prop
  | const (c : ℝ) : w704041 C 0 (fun _ => c)
  | gen {g : X → ℝ} : g ∈ C.G → w704041 C 1 g
  | add {d : ℕ} {f g : X → ℝ} : w704041 C d f → w704041 C d g → w704041 C d (fun x => f x + g x)
  | mul {d e : ℕ} {f g : X → ℝ} : w704041 C d f → w704041 C e g → w704041 C (d + e) (fun x => f x * g x)
  | mono {d e : ℕ} {f : X → ℝ} : d ≤ e → w704041 C d f → w704041 C e f
  | congr {d : ℕ} {f g : X → ℝ} : (∀ x ∈ C.U, g x = f x) → w704041 C d f → w704041 C d g

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def w858669 {X V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (C : w151962 X) (d : ℕ) (F : X → V) : Prop :=
  ∀ l : V →L[ℝ] ℝ, w704041 C d (fun x => l (F x))
def w199456 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (U : Set X) (F : X → V) (x : X) : Prop :=
  x ∈ U ∧ F x = 0 ∧ Function.Bijective (fderiv ℝ F x)
def w830823 (C : w151962 X) (d b : ℕ) : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (F : X → V),
    w858669 C d F → ∀ Z : Finset X, (∀ x ∈ Z, w199456 C.U F x) → Z.card ≤ b
def w151962.ext {X : Type} (C : w151962 X) (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] : w151962 (X × W) :=
  ⟨C.U ×ˢ univ, {h | (∃ g ∈ C.G, h = fun p => g p.1) ∨ ∃ l : W →L[ℝ] ℝ, h = fun p => l p.2}⟩
def w763517 (C : w151962 X) (b : ℕ → ℕ) : Prop :=
  ∀ (M : ℕ) (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W],
    finrank ℝ X + finrank ℝ W ≤ M → w830823 (C.ext W) M (b M)
def w151962.v807956 {X : Type} (C : w151962 X) (g : X → ℝ) : w151962 X :=
  ⟨{x | x ∈ C.U ∧ g x ≠ 0}, insert (fun x => (g x)⁻¹) C.G⟩
def w151962.v179057 {X : Type} (C : w151962 X) (r : X → ℂ) : w151962 X :=
  ⟨C.U, insert (fun x => (r x).re) (insert (fun x => (r x).im) C.G)⟩
def w151962.v227210 {X Y : Type} (C : w151962 X) (D : w151962 Y) : w151962 (X × Y) :=
  ⟨C.U ×ˢ D.U, {h | (∃ g ∈ C.G, h = fun p => g p.1) ∨ ∃ g ∈ D.G, h = fun p => g p.2}⟩
def v374654 (C : w151962 X) : Prop := IsOpen C.U ∧ ∀ g ∈ C.G, ContDiffOn ℝ 1 g C.U
structure w759782 (C : w151962 X) (α : ℕ) (ξ : X → X →L[ℝ] X) : Prop where
  smooth : v374654 C
  bij : ∀ x ∈ C.U, Function.Bijective (ξ x)
  frame : ∀ g ∈ C.G, ∀ e : X, w704041 C α (fun x => fderiv ℝ g x (ξ x e))
  w749805 : ∃ ρ, w704041 C α ρ ∧ (∀ x ∈ C.U, 0 ≤ ρ x) ∧ ∀ R : ℝ, IsCompact {x | x ∈ C.U ∧ ρ x ≤ R}
  sep : ∀ x ∈ C.U, ∀ ζ : X, ζ ≠ 0 → ∃ g ∈ C.G, fderiv ℝ g x ζ ≠ 0
structure w446365 (C : w151962 X) (α : ℕ) (ξ : X → X →L[ℝ] X) (K : ℕ) (c : X → ℂ) : Prop where
  diff : ContDiffOn ℝ 1 c C.U
  ex : ∃ (μ : X → ℂ) (A : X → X →L[ℝ] ℂ) (k : ℕ) (g : Fin k → X → ℝ), k ≤ α ∧
    DifferentiableOn ℝ μ C.U ∧ (∀ x ∈ C.U, μ x ≠ 0 ∧ ∀ ζ, fderiv ℝ c x ζ = μ x * A x ζ) ∧
    (∀ e : X, w858669 C α (fun x => A x (ξ x e))) ∧ (∀ i, w704041 C α (g i) ∧ ∀ x ∈ C.U, |g i x| ≤ K) ∧
    ∀ x ∈ C.U, ∀ ζ, |(fderiv ℝ μ x ζ / μ x).im| ≤ ∑ i, |fderiv ℝ (g i) x ζ|
end

def v575289 : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : w151962 X),
    (v374654 C → ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (d : ℕ)
      (F : X → V), w858669 C d F → ContDiffOn ℝ 1 F C.U) ∧
    (∀ α ξ d f, w759782 C α ξ → w704041 C d f → ∀ e, w704041 C (d + α) (fun x => fderiv ℝ f x (ξ x e))) ∧
    (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (d : ℕ)
      (L : X → X →L[ℝ] V), (∀ e, w858669 C d (fun x => L x e)) →
      (finrank ℝ V = finrank ℝ X → ∃ J, w704041 C (finrank ℝ X * d) J ∧
        ∀ x, J x ≠ 0 ↔ Function.Bijective (L x)) ∧
      (finrank ℝ V + 1 = finrank ℝ X → ∃ t : X → X, w858669 C (finrank ℝ X * d) t ∧
        ∀ x, L x (t x) = 0 ∧ (Function.Surjective (L x) ↔ t x ≠ 0))) ∧
    (∀ d (f : X → ℂ), w858669 C d f ↔ w704041 C d (fun x => (f x).re) ∧ w704041 C d (fun x => (f x).im)) ∧
    (∀ d (f : X → ℝ), w858669 C d f ↔ w704041 C d f) ∧
    (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (d e : ℕ) (L : X → X →L[ℝ] V) (t : X → X),
      (∀ v, w858669 C d (fun x => L x v)) → w858669 C e t → w858669 C (d + e) (fun x => L x (t x))) ∧
    ∀ d e (f g : X → ℂ), w858669 C d f → w858669 C e g → w858669 C (d + e) (fun x => f x * g x)
def w849272 : Prop :=
  ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (C : w151962 X) (D : w151962 Y) (b : ℕ → ℕ),
    (∀ (φ : Y → X) (e : ℕ), 1 ≤ e → v374654 C → IsOpen D.U → MapsTo φ D.U C.U → InjOn φ D.U →
      (∀ y ∈ D.U, DifferentiableAt ℝ φ y ∧ Function.Bijective (fderiv ℝ φ y)) →
      (∀ h ∈ D.G, ∃ f, w704041 C e f ∧ ∀ y ∈ D.U, h y = f (φ y)) → w763517 C b → w763517 D (fun M => b (e * M))) ∧
    (v374654 C → w763517 C b → w763517 (C.ext Y) b) ∧
    (v374654 C → w763517 C b → ∀ M, finrank ℝ X ≤ M → w830823 C M (b M)) ∧
    ∀ (n : ℕ) (O : Fin n → Set X), C.U ⊆ ⋃ i, O i → (∀ i, w763517 ⟨C.U ∩ O i, C.G⟩ b) →
      w763517 C (fun M => n * b M)
def w245845 : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : w151962 X)
    (b : ℕ → ℕ) (e : ℕ), v374654 C →
    (∀ (r : X → ℂ) (p : X × ℂ → ℂ), ContDiffOn ℝ 1 r C.U → w858669 (C.ext ℂ) e p →
      (∀ x ∈ C.U, p (x, r x) = 0 ∧ Function.Bijective (fderiv ℝ (fun y => p (x, y)) (r x))) →
      w763517 C b → w763517 (C.v179057 r) (fun M => b (M + e + 2))) ∧
    (∀ g, w704041 C e g → w763517 C b → w763517 (C.v807956 g) (fun M => b (M + e + 3))) ∧
    ∀ (r : X → ℂ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (F : X → V), w858669 (C.v179057 r) e F →
      ∃ F' : X × ℂ → V, w858669 (C.ext ℂ) e F' ∧ ∀ x ∈ C.U, F x = F' (x, r x)
def w065889 : Prop :=
  ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (C : w151962 X) (α : ℕ)
    (ξ : X → X →L[ℝ] X), 2 ≤ α → w759782 C α ξ →
    (∀ e g, w704041 C e g → w759782 (C.v807956 g) (α + e + 2) ξ ∧
      ∀ K c, w446365 C α ξ K c → w446365 (C.v807956 g) (α + e + 2) ξ K c) ∧
    w759782 (C.ext Y) α (fun p => (ξ p.1).prodMap (ContinuousLinearMap.id ℝ Y)) ∧
    ∀ (D : w151962 Y) (η : Y → Y →L[ℝ] Y), w759782 D α η →
      w759782 (C.v227210 D) α (fun p => (ξ p.1).prodMap (η p.2)) ∧
      ∀ K c, w446365 D α η K c → w446365 (C.v227210 D) α (fun p => (ξ p.1).prodMap (η p.2)) K (fun p => c p.2)
def w513889 : Prop := w763517 (⟨univ, ∅⟩ : w151962 (Fin 0 → ℂ)) (fun M => (M + 2) ^ (4 * (M + 1) ^ 2))
def Lift {X V : Type} [NormedAddCommGroup X] [NormedAddCommGroup V] [NormedSpace ℝ V] (U : Set X)
    (H : X → V) (v d : V) (a b : ℝ) (σ : ℝ → X) : Prop :=
  ContinuousOn σ (Icc a b) ∧ ∀ t ∈ Icc a b, σ t ∈ U ∧ H (σ t) = v + t • d
def w189897 {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (U : Set X) (H : X → V) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 1 H U ∧ ∀ x ∈ U, Function.Bijective (fderiv ℝ H x)
def w989819 : Prop :=
  ∀ (X V : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (U : Set X) (H : X → V),
    w189897 U H →
    (∀ (a b : ℝ) (σ σ' : ℝ → X), ContinuousOn σ (Icc a b) → ContinuousOn σ' (Icc a b) →
      (∀ t ∈ Icc a b, σ t ∈ U ∧ σ' t ∈ U ∧ H (σ t) = H (σ' t)) → (∃ t ∈ Icc a b, σ t = σ' t) →
        ∀ t ∈ Icc a b, σ t = σ' t) ∧
    (∀ v d a b σ, Lift U H v d a b σ → ∀ t ∈ Ioo a b, ∃ ζ, HasDerivAt σ ζ t ∧ fderiv ℝ H (σ t) ζ = d) ∧
    ∀ w176945 : Set X, IsCompact w176945 → w176945 ⊆ U → ∃ ε > 0, ∀ x ∈ w176945, ∃ s : V → X,
      ContinuousOn s (ball (H x) ε) ∧ s (H x) = x ∧ ∀ v ∈ ball (H x) ε, s v ∈ U ∧ H (s v) = v
def w053411 : Prop :=
  ∀ (X V : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (U : Set X) (H : X → V)
    (ρ : X → ℝ) (R₀ : ℝ) (ι : Type) [Fintype ι] (p : ι → X) (d : ι → V), w189897 U H →
    ContDiffOn ℝ 1 ρ U → (∀ R : ℝ, IsCompact {x | x ∈ U ∧ ρ x ≤ R}) →
    (∀ i, p i ∈ U ∧ ρ (p i) ≤ R₀ ∧ d i ≠ 0) →
      ∃ R, R₀ < R ∧ R < R₀ + 1 ∧ ∀ i, ∃ (τ : ℝ) (σ : ℝ → X), 0 < τ ∧ Lift U H (H (p i)) (d i) 0 τ σ ∧
        σ 0 = p i ∧ ρ (σ τ) = R ∧ ∃ ζ, fderiv ℝ H (σ τ) ζ = d i ∧ fderiv ℝ ρ (σ τ) ζ ≠ 0
def w186441 : Prop :=
  ∀ (X V : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (C : w151962 X) (M b : ℕ)
    (ξ : X → X →L[ℝ] X) (F : X → V) (u : X → ℝ) (E : Finset X), w759782 C M ξ → w830823 C M b →
    w858669 C M F → w189897 C.U (fun x => (F x, u x)) → (∀ x ∈ E, x ∈ C.U ∧ F x = 0) →
      ∃ (n : ℕ) (a a' : Fin n → ℝ) (σ : Fin n → ℝ → X), n ≤ b ∧
        (∀ j, Lift C.U (fun x => (F x, u x)) (0, 0) (0, 1) (a j) (a' j) (σ j)) ∧
        ∀ x ∈ E, ∃ j, ∃ t ∈ Ioo (a j) (a' j), σ j t = x
def w933254 : Prop :=
  ∀ (a b V B ε : ℝ) (G : ℕ) (κ κ' w976281 : ℝ → ℂ) (Φ Φ' : ℝ → ℝ) (E : Fin G → Finset ℝ), 0 < ε → 0 ≤ V →
    0 ≤ B → (∀ t ∈ Ioo a b, HasDerivAt κ (κ' t) t ∧ HasDerivAt κ' (w976281 t) t ∧ κ' t ≠ 0 ∧
      HasDerivAt Φ (Φ' t) t ∧ |(w976281 t / κ' t).im| ≤ Φ' t ∧ |Φ t| ≤ V ∧ ‖κ t‖ ≤ B) →
    (∀ g, ∀ t ∈ E g, t ∈ Ioo a b ∧ (κ t * Complex.exp (-((g : ℝ) / G : ℝ) * Complex.I)).im = 0) →
    (∀ g, ∀ t ∈ E g, ∀ t' ∈ E g, t < t' → ∃ s ∈ Icc t t', ε ≤ ‖κ s - κ t‖) →
      (∑ g, ((E g).card : ℝ)) ≤ (16 * V + 4) * (2 * G + 16 * B / ε + 8)
def w261240 : Prop :=
  ∀ (X V : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (C : w151962 X) (M K : ℕ) (b : ℕ → ℕ)
    (ξ : X → X →L[ℝ] X) (c : X → ℂ) (F : X → V) (Z : Finset X), 10 ≤ M → 1 ≤ K → finrank ℝ X ≤ M →
    Monotone b → w763517 C b → w759782 C M ξ → w446365 C M ξ K c → w858669 C M F →
    (∀ x ∈ Z, w199456 C.U (fun y => (F y, c y)) x) → Z.card ≤ K * M ^ 4 * b (M ^ 10)
def w135023 : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : w151962 X) (D : w151962 ℂ)
    (K : ℕ) (b : ℕ → ℕ) (ξ : X → X →L[ℝ] X) (η : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (r : ℂ → ℂ)
    (g : ℂ × ℂ → ℝ) (c : ℂ × ℂ → ℂ), 1 ≤ K → Monotone b → w759782 C 30 ξ → v374654 D →
    ContDiffOn ℝ 1 r D.U → w704041 (D.ext ℂ) 2 g →
    w759782 ⟨{p | p.1 ∈ D.U ∧ 0 < g p}, ((D.ext ℂ).v807956 g).G⟩ 30 η →
    w446365 ⟨{p | p.1 ∈ D.U ∧ 0 < g p}, ((D.ext ℂ).v807956 g).G⟩ 30 η K c →
    (∀ z ∈ D.U, 0 < g (z, r z) ∧ c (z, r z) = 0 ∧
      Function.Bijective (fderiv ℝ (fun y => c (z, y)) (r z))) →
    w763517 (C.v227210 D) b → w763517 (C.v227210 (D.v179057 r)) (fun M => K * (M + 30) ^ 4 * b ((M + 30) ^ 11))
def Base (D : w151962 ℂ) (n : ℕ) : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : w151962 X) (b : ℕ → ℕ),
    v374654 C → Monotone b → w763517 C b → w763517 (C.v227210 D) (fun M => b (M + n))
def w207047 : Prop :=
  (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : w151962 X) (α : ℕ)
    (ξ : X → X →L[ℝ] X),
    (∀ α', α ≤ α' → w759782 C α ξ → w759782 C α' ξ) ∧
    (∀ r : X → ℂ, w759782 C α ξ → ContDiffOn ℝ 1 r C.U →
      (∀ e, w858669 (C.v179057 r) α (fun x => fderiv ℝ r x (ξ x e))) → w759782 (C.v179057 r) α ξ) ∧
    ∀ e g, v374654 C → w704041 C e g → w759782 (C.v807956 g) α ξ → w759782 ⟨{x | x ∈ C.U ∧ 0 < g x}, (C.v807956 g).G⟩ α ξ) ∧
  (∀ (U : Set ℂ) (x : ℂ → ℂ), IsOpen U → DifferentiableOn ℂ x U → InjOn x U → (∀ z ∈ U, deriv x z ≠ 0) →
    Base ⟨U, {fun z => (x z).re, fun z => (x z).im}⟩ 0) ∧
  ∀ (D : w151962 ℂ) (n e : ℕ), v374654 D → Base D n →
    (∀ n', n ≤ n' → Base D n') ∧
    (∀ (r : ℂ → ℂ) (p : ℂ × ℂ → ℂ), ContDiffOn ℝ 1 r D.U → w858669 (D.ext ℂ) e p →
      (∀ z ∈ D.U, p (z, r z) = 0 ∧ ∃ w ≠ 0, HasDerivAt (fun y => p (z, y)) w (r z)) →
      Base (D.v179057 r) (n + e + 2)) ∧
    ∀ g, w704041 D e g → (∀ z ∈ D.U, g z ≠ 0) → Base ⟨D.U, insert (fun z => (g z)⁻¹) D.G⟩ (n + e + 3)

def w188036 (z : ℂ) : ℂ := EisensteinSeries.E2 (UpperHalfPlane.ofComplex z)
def w137746 (z : ℂ) : ℂ := ModularForm.E₄ (UpperHalfPlane.ofComplex z)
def w316332 (z : ℂ) : ℂ := ModularForm.E₆ (UpperHalfPlane.ofComplex z)
def w763186 (z : ℂ) : ℂ := ModularForm.eta z ^ 4
def v113116 (z : ℂ) : ℂ := w137746 z / w763186 z ^ 2
def w731638 (z : ℂ) : ℂ := w316332 z / w763186 z ^ 3
def v153280 (z : ℂ) : ℂ := w188036 z / w763186 z
def w520537 : ℂ := 2 * Real.pi * Complex.I
def w926555 (z : ℂ) : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (w520537 * w763186 z)⁻¹
def w847787 : Prop :=
  (∀ z ∈ w099071.v017302, w763186 z ≠ 0 ∧ w763186 z ^ 6 = w849597 z ∧ v113116 z ^ 3 - w731638 z ^ 2 = 1728 ∧ w099071.w478872 z = v113116 z ^ 3 ∧
    HasDerivAt w763186 (w520537 * w763186 z * (w763186 z * v153280 z / 6)) z ∧ HasDerivAt v113116 (w520537 * w763186 z * (-w731638 z / 3)) z ∧
    HasDerivAt w731638 (w520537 * w763186 z * (-v113116 z ^ 2 / 2)) z ∧
    HasDerivAt v153280 (w520537 * w763186 z * (-(v153280 z ^ 2 + v113116 z) / 12)) z ∧
    HasDerivAt w188036 (w520537 * (w188036 z ^ 2 - w137746 z) / 12) z ∧ HasDerivAt w137746 (w520537 * (w188036 z * w137746 z - w316332 z) / 3) z ∧
    HasDerivAt w316332 (w520537 * (w188036 z * w316332 z - w137746 z ^ 2) / 2) z) ∧
  ∀ z : ℂ, 7 / 10 ≤ z.im → ‖w188036 z - 1‖ ≤ 120 * ‖w099071.w221971 z‖ ∧ ‖w137746 z - 1‖ ≤ 1200 * ‖w099071.w221971 z‖ ∧
    ‖w316332 z - 1‖ ≤ 2520 * ‖w099071.w221971 z‖ ∧ ‖w763186 z / w099071.w221971 (z / 6) - 1‖ ≤ 10 * ‖w099071.w221971 z‖
structure w719490 (D : w151962 ℂ) : Prop where
  sub : D.U ⊆ w099071.v017302
  base : Base D 100
  nice : w759782 D 10 w926555
  p2 : w858669 D 1 v113116
  w042049 : w858669 D 1 w731638
  ex : ∃ (w253539 lam w952561 : ℂ → ℂ) (a : ℂ) (g : Fin 3 → ℂ → ℝ), w858669 D 2 w253539 ∧ w858669 D 2 lam ∧ w858669 D 2 w952561 ∧
    DifferentiableOn ℂ w253539 D.U ∧ DifferentiableOn ℂ lam D.U ∧ (∀ i, w704041 D 2 (g i)) ∧
    ∀ z ∈ D.U, lam z * w952561 z = 1 ∧ ‖(v153280 z - w253539 z) * w952561 z‖ < 1 ∧ (∀ i, |g i z| ≤ 1) ∧
      ‖(z - a) * w763186 z * lam z‖ ≤ 1 / 4 ∧ ∀ e : ℂ, |(w520537 * w188036 z / 6 * e).im| +
        4 * (‖deriv (fun w => (w - a) * w763186 w * lam w) z‖ +
          ‖deriv (fun w => (w - a) * w763186 w * (v153280 w - w253539 w)) z‖) * ‖e‖ ≤ ∑ i, |fderiv ℝ (g i) z e|
def w585370 : Prop :=
  ∀ D : w151962 ℂ, w719490 D → ∃ D' : w151962 ℂ, D'.U = D.U ∧ w759782 D' 30 w926555 ∧ w858669 D' 6 id ∧ w858669 D' 6 w188036 ∧
    w858669 D' 6 w137746 ∧ w858669 D' 6 w316332 ∧ w858669 D' 6 (fun z => (w849597 z)⁻¹) ∧
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : w151962 X)
      (ξ : X → X →L[ℝ] X) (b : ℕ → ℕ), Monotone b → w759782 C 30 ξ → w763517 C b →
        w763517 (C.v227210 D') (fun M => (M + 100) ^ 2000 * b ((M + 100) ^ 2000))
def w153466 : Prop :=
  ∀ z₀ : ℂ, 3 / 4 ≤ z₀.im → z₀.im ≤ 20 → ∃ D, w719490 D ∧ ball z₀ (1 / 10 ^ 224) ⊆ D.U
def w710860 : Prop := ∀ a : ℝ, ∃ D, w719490 D ∧ {z : ℂ | |z.re - a| ≤ 1 / 8 ∧ 20 ≤ z.im} ⊆ D.U
def w631781 (N : ℕ) : w151962 (Fin N → ℂ) :=
  ⟨{z | ∀ i, |(z i).re| < 1 ∧ 3 / 4 < (z i).im},
    {h | ∃ i, ∃ f ∈ ({id, w188036, w137746, w316332, fun z => (w849597 z)⁻¹} : Set (ℂ → ℂ)),
      (h = fun z => (f (z i)).re) ∨ h = fun z => (f (z i)).im}⟩
def w740711 : Prop := ∀ N, w763517 (w631781 N) (fun M => w731930 6 (M + 16))

end

end w160848.K
