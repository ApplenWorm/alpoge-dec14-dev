import P.M33554
import P.M57357

noncomputable section

namespace w439130.w618655

open MvPolynomial w902588

structure w523303 : Type 1 where
  K : Type
  [field : Field K]
  [alg : Algebra ℂ K]
  [w482450 : w030724 ℂ K]
  z : Fin 2 → K
  top : IntermediateField.adjoin ℂ (Set.range z) = ⊤

attribute [instance] w523303.field w523303.alg w523303.w482450

def w668302 (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (f : K) : ℕ := (v964276 k f).w438562.toNat

def w455305 (D : ℕ) (y : ℕ × ℕ → ℂ) : MvPolynomial (Fin 2) ℂ :=
  ∑ m ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1), C (y m) * X 0 ^ m.1 * X 1 ^ m.2

namespace w523303
variable (C : w523303)

def w943908 (n : ℕ) : Prop := ∃ G : MvPolynomial (Fin 2) ℂ, G ≠ 0 ∧ G.totalDegree ≤ n ∧ aeval C.z G = 0

def w662836 (a : Fin 2 → ℂ) : Prop := ∀ p : MvPolynomial (Fin 2) ℂ, aeval C.z p = 0 → eval a p = 0

def v602622 (D : ℕ) (y : Bool × ℕ × ℕ → ℂ) : C.K := aeval C.z (w455305 D fun m => y (true, m)) / aeval C.z (w455305 D fun m => y (false, m))

end w523303

variable (Γ : w289150) (C : ∀ π, Γ.X π → w523303)

def w628217 : Prop := (∃ n : Γ.P → ℕ, w733139 n ∧ ∀ π x, (C π x).w943908 (n π)) ∧
  v282432 (Γ.v952775 fun _ => Fin 2) fun π x => (C π x.1).w662836 x.2

def w490344 (φ : ∀ π x, (C π x).K) : Prop := (∃ e : Γ.P → ℕ, w733139 e ∧ ∀ π x, w668302 ℂ (φ π x) ≤ e π) ∧
  v282432 (Γ.v284890.v952775 fun _ => Bool × ℕ × ℕ) fun p x => φ p.1 x.1 = (C p.1 x.1).v602622 p.2 x.2

def w507035 (Q : ∀ π x, w877358 ℂ (C π x).K) : Prop :=
  v282432 (Γ.v284890.v952775 fun _ => Bool × ℕ × ℕ) fun p x => (Q p.1 x.1).v494659 1 ((C p.1 x.1).v602622 p.2 x.2)

def w765830 (W : Γ.P → Type) (φ : ∀ π x, W π → (C π x).K) : Prop :=
  w490344 (Γ.v498322 W) (fun p x => C p.1 x) fun p x => φ p.1 x p.2

def w960550 (W : Γ.P → Type) (Q : ∀ π x, W π → w877358 ℂ (C π x).K) : Prop :=
  w507035 (Γ.v498322 W) (fun p x => C p.1 x) fun p x => Q p.1 x p.2

variable {Γ} {Γ' : w289150}

abbrev Hom.v539520 (ρ : Hom Γ' Γ) (C : ∀ π, Γ.X π → w523303) : ∀ π, Γ'.X π → w523303 := fun π x => C (ρ.par π) (ρ.pt x)

variable {C}

theorem w628217.pull (h : w628217 Γ C) (ρ : Hom Γ' Γ) : w628217 Γ' (ρ.v539520 C) :=
  let ⟨⟨_, t, d⟩, h⟩ := h; ⟨⟨_, t.comp ρ.w050328, fun _ _ => d _ _⟩, h.pull (ρ.v952775 _)⟩

theorem w490344.pull {φ} (h : w490344 Γ C φ) (ρ : Hom Γ' Γ) : w490344 Γ' (ρ.v539520 C) fun π x => φ (ρ.par π) (ρ.pt x) :=
  let ⟨⟨_, t, d⟩, h⟩ := h; ⟨⟨_, t.comp ρ.w050328, fun _ _ => d _ _⟩, h.pull (ρ.v284890.v952775 _)⟩

theorem w507035.pull {Q} (h : w507035 Γ C Q) (ρ : Hom Γ' Γ) : w507035 Γ' (ρ.v539520 C) fun π x => Q (ρ.par π) (ρ.pt x) :=
  v282432.pull h (ρ.v284890.v952775 _)

theorem w490344.congr {φ ψ} (h : w490344 Γ C φ) (e : ∀ π x, ψ π x = φ π x) : w490344 Γ C ψ := by
  rwa [show ψ = φ from funext fun π => funext fun x => e π x]

theorem w765830.pull {W φ} (h : w765830 Γ C W φ) (ρ : Hom Γ' Γ) :
    w765830 Γ' (ρ.v539520 C) (fun π => W (ρ.par π)) fun π x => φ (ρ.par π) (ρ.pt x) := w490344.pull h (ρ.v498322 W)

theorem w960550.pull {W Q} (h : w960550 Γ C W Q) (ρ : Hom Γ' Γ) :
    w960550 Γ' (ρ.v539520 C) (fun π => W (ρ.par π)) fun π x => Q (ρ.par π) (ρ.pt x) := w507035.pull h (ρ.v498322 W)

theorem w765830.v601682 {W φ} (h : w765830 Γ C W φ) (ρ : Hom Γ' Γ) (j : ∀ π, W (ρ.par π)) :
    w490344 Γ' (ρ.v539520 C) fun π x => φ (ρ.par π) (ρ.pt x) (j π) := w490344.pull h (ρ.tov167553 j)

theorem w960550.v601682 {W Q} (h : w960550 Γ C W Q) (ρ : Hom Γ' Γ) (j : ∀ π, W (ρ.par π)) :
    w507035 Γ' (ρ.v539520 C) fun π x => Q (ρ.par π) (ρ.pt x) (j π) := w507035.pull h (ρ.tov167553 j)

theorem w765830.intro {W : Γ.P → Type} {φ : ∀ π x, W π → (C π x).K} (h : ∀ (Γ' : w289150) (ρ : Hom Γ' Γ)
    (j : ∀ π, W (ρ.par π)), w490344 Γ' (ρ.v539520 C) fun π x => φ (ρ.par π) (ρ.pt x) (j π)) : w765830 Γ C W φ :=
  h _ (.v866576 Γ W) fun p => p.2

theorem w960550.intro {W : Γ.P → Type} {Q : ∀ π x, W π → w877358 ℂ (C π x).K} (h : ∀ (Γ' : w289150) (ρ : Hom Γ' Γ)
    (j : ∀ π, W (ρ.par π)), w507035 Γ' (ρ.v539520 C) fun π x => Q (ρ.par π) (ρ.pt x) (j π)) : w960550 Γ C W Q :=
  h _ (.v866576 Γ W) fun p => p.2

end w439130.w618655
