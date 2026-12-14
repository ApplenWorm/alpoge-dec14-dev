import P.M33888
import P.M05916

noncomputable section

open MvPolynomial Filter Topology w341306
open scoped InnerProductSpace

namespace w675311

variable {N p : ℕ} {J : Type}

def v015178 {A : Type} [CommRing A] {c : ℕ} (G : J → MvPolynomial (Fin N) A) (ι : Fin c → J) (κ : Fin c → Fin N) :
    MvPolynomial (Fin N) A := (Matrix.of fun i j => pderiv (κ j) (G (ι i))).det

def v439092 (G : J → w704041 N) : Set (Fin N → ℂ) := {x | x ≠ 0 ∧ ∀ j, eval x (G j) = 0}

def w577132 (U : Set (Fin p → ℂ)) (f : (Fin p → ℂ) → w704041 N) : Prop := ∀ α, AnalyticOnNhd ℂ (fun y => (f y).coeff α) U

structure w505523 (n d a b : ℕ) (U : Set (Fin p → ℂ)) (G : (Fin p → ℂ) → J → w704041 N) : Prop where
  isOpen : IsOpen U
  holo : ∀ j, w577132 U fun y => G y j
  form : ∀ y ∈ U, ∀ j, (G y j).IsHomogeneous d
  smooth : ∀ y ∈ U, ∀ x ∈ v439092 (G y), ∃ (ι : Fin (N - (n + 1)) → J) (κ : Fin (N - (n + 1)) → Fin N),
    eval x (v015178 (G y) ι κ) ≠ 0 ∧
      ∀ᶠ q in 𝓝 (y, x), (∀ i, eval q.2 (G q.1 (ι i)) = 0) → ∀ j, eval q.2 (G q.1 j) = 0
  canonical : ∃ (e : ℕ) (γ : (Fin p → ℂ) → Fin N → (Fin a → Fin (n + 1) → Fin N) → w704041 N),
    (∀ l S, w577132 U fun y => γ y l S) ∧ ∀ y ∈ U, w487496 n a b e (Ideal.span (Set.range (G y))) (γ y)

def w219778 (d : ℕ) (G : (Fin p → ℂ) → J → w704041 N) (y v : Fin p → ℂ) : J → w704041 N :=
  fun j => ∑ α ∈ w276638 N d, monomial α (fderiv ℂ (fun y' => (G y' j).coeff α) y v)

def w909775 (Z : Set (Fin N → ℂ)) (f : (Fin N → ℂ) → ℂ) : Prop :=
  ∀ x ∈ Z, ∃ g : (Fin N → ℂ) → ℂ, AnalyticAt ℂ g x ∧ ∀ᶠ x' in 𝓝[Z] x, f x' = g x'

abbrev w807669 : Type := lp (fun _ : ℕ => ℂ) 2

abbrev v821188 (N : ℕ) (J : Type) : Type := (J → w704041 N) → (J → w704041 N) →ₗ[ℂ] w807669

def w456816 (d : ℕ) (θ : v821188 N J) (G : (Fin p → ℂ) → J → w704041 N) (y v : Fin p → ℂ) : w807669 := θ (G y) (w219778 d G y v)

def w907786 (d : ℕ) (θ : v821188 N J) (G : (Fin p → ℂ) → J → w704041 N) (y : Fin p → ℂ) : ℝ :=
  w923969 fun i => w456816 d θ G y (Pi.single i 1)

structure w869881 (n d a b : ℕ) (c : ℝ) (θ : v821188 N J) : Prop where
  pos : 0 < c
  cont : ∀ (p : ℕ) (U : Set (Fin p → ℂ)) G, w505523 n d a b U G → ∀ v v',
    ContinuousOn (fun y => ⟪w456816 d θ G y v, w456816 d θ G y v'⟫_ℂ) U
  support : ∀ (p : ℕ) (U : Set (Fin p → ℂ)) G, w505523 n d a b U G → ∀ y ∈ U, 0 < w907786 d θ G y → ∀ v,
    v788731 (fun s => w907786 d θ G (y + s • v)) 0 (c * ‖w456816 d θ G y v‖ ^ 2)
  invariant : ∀ (p : ℕ) (U : Set (Fin p → ℂ)) G G' (g : (Fin p → ℂ) → Matrix (Fin N) (Fin N) ℂ),
    w505523 n d a b U G → w505523 n d a b U G' → (∀ i j, AnalyticOnNhd ℂ (fun y => g y i j) U) →
    (∀ y ∈ U, (g y).det ≠ 0 ∧ ∀ x, x ∈ v439092 (G' y) ↔ (g y).mulVec x ∈ v439092 (G y)) →
      ∀ y ∈ U, ∀ v, ‖w456816 d θ G' y v‖ = ‖w456816 d θ G y v‖
  bound : ∃ (B : ℝ) (e e' : ℕ), ∀ (p : ℕ) (U : Set (Fin p → ℂ)) G, w505523 n d a b U G → ∀ y ∈ U, ∀ (v) (R ρ : ℝ), 1 ≤ R →
    0 ≤ ρ → (∀ j α, ‖(G y j).coeff α‖ ≤ R ∧ ‖(w219778 d G y v j).coeff α‖ ≤ 1) →
    (∀ x ∈ v439092 (G y), ‖x‖ = 1 → ∃ (ι : Fin (N - (n + 1)) → J) (κ : Fin (N - (n + 1)) → Fin N),
      ρ ≤ ‖eval x (v015178 (G y) ι κ)‖) → ‖w456816 d θ G y v‖ * ρ ^ e' ≤ B * R ^ e

def w659242 (n d a b : ℕ) (θ : v821188 N J) : Prop := ∀ (p : ℕ) (U : Set (Fin p → ℂ)) G, w505523 n d a b U G →
  ∀ y ∈ U, ∀ v, w456816 d θ G y v = 0 → ∃ Y : Fin N → (Fin N → ℂ) → ℂ, (∀ i, w909775 (v439092 (G y)) (Y i)) ∧
    ∀ x ∈ v439092 (G y), (∀ i (t : ℂ), t ≠ 0 → Y i (t • x) = t * Y i x) ∧
      ∀ j, ∑ i, eval x (pderiv i (G y j)) * Y i x = eval x (w219778 d G y v j)

def w023567 (a b : ℕ) : Prop := ∀ (N n d : ℕ) (J : Type) [Fintype J], ∃ (c : ℝ) (θ : v821188 N J),
  w869881 n d a b c θ ∧ w659242 n d a b θ

end w675311
