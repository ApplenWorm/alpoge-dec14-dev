module
public import P.M87410
public import P.M91011

@[expose] public section

noncomputable section

namespace w439130.w408040.w597018

open w351061 MvPolynomial Module

structure w895891 (R : ℕ) : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  x : Fin (R + 1) → K
  x_zero : x 0 = 1
  x_ne : ∀ i, x i ≠ 0
  w501751 : IntermediateField.adjoin ℚ (Set.range x) = ⊤

attribute [instance] w895891.field w895891.charZero

variable {R : ℕ}

def w895891.w712523 (Q : w895891 R) {F : Type} [Field F] [CharZero F] (T : Set (Fin (R + 1) → F)) :
    Prop :=
  ∀ G : MvPolynomial (Fin (R + 1)) ℚ, (∀ v ∈ T, aeval v G = 0) → aeval Q.x G = 0

def w895891.v527894 (Q : w895891 R) {F : Type} [Field F] [CharZero F] (T : Set (Fin (R + 1) → F)) :
    Prop :=
  ∀ A : Subalgebra ℚ Q.K, A.FG → ∀ hA : ∀ i, Q.x i ∈ A,
    {v ∈ T | ¬ ∃ φ : A →ₐ[ℚ] F, ∀ i, φ ⟨Q.x i, hA i⟩ = v i}.Finite

def w895891.v399641 (Q : w895891 R) (n : ℕ) (w107538 : Basis (Fin n) Q.K (Derivation ℚ Q.K Q.K)) : Pair where
  K := Q.K
  M := R
  x := Q.x
  x_zero := Q.x_zero
  x_ne := Q.x_ne
  w501751 := Q.w501751
  n := n
  w107538 := w107538
  r := 1
  g := fun _ => 1
  deg := fun _ => 0
  homogeneous := fun _ => isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

def w290733 {K : Type} [Field K] [CharZero K] {ι : Type} {n k : ℕ} (x : ι → K) (w107538 : Fin n → Derivation ℚ K K)
    (e : Fin k → ι) (I : Fin (n + 1) → Fin k) : K :=
  w078202 (x ∘ e) (fun j i => w107538 j (x (e i))) I

def v710062 {F : Type} [Field F] {k : ℕ} (z : Fin k → F) (θ : F) : Fin (k + 2) → F :=
  Fin.cons (α := fun _ => F) 1 (Fin.snoc (α := fun _ => F) z θ)

def w011032 {k : ℕ} (l : Fin k) : Fin (k + 2) := l.castSucc.succ

theorem w060331 {F : Type} [Field F] {k : ℕ} (z : Fin k → F) (θ : F) (l : Fin k) :
    v710062 z θ (w011032 l) = z l := by
  simp [v710062, w011032]

theorem w507560 {F : Type} [Field F] {k : ℕ} (z : Fin k → F) (θ : F) : v710062 z θ 0 = 1 := by
  simp [v710062]

theorem w108126 {F : Type} [Field F] {k : ℕ} (z : Fin k → F) (θ : F) : v710062 z θ (Fin.last (k + 1)) = θ := by
  rw [← Fin.succ_last]
  simp [v710062]

end w439130.w408040.w597018
