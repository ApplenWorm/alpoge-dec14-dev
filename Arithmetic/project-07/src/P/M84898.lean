module
public import P.M06465
public import P.M29620

@[expose] public section

noncomputable section

namespace w439130.w642147

open NumberField Height IsDedekindDomain Real Module MvPolynomial w351061 w439130.w408040.w597018

def w512744 {k n : ℕ} (j : Fin (k + 1)) : Fin (k + n + 1) := ⟨j, by omega⟩

def w247721 {k n : ℕ} (i : Fin n) : Fin (k + n + 1) := ⟨k + 1 + i, by omega⟩

def w802733 {A : Type} {k n : ℕ} (ρ : Fin (k + 1) → A) (x : Fin n → A) : Fin (k + n + 1) → A := fun i =>
  if h : (i : ℕ) < k + 1 then ρ ⟨i, h⟩ else x ⟨i - (k + 1), by have := i.isLt; omega⟩

def w388467 {k n : ℕ} (a : Fin (k + 2)) : MvPolynomial (Fin (k + n + 1)) ℤ :=
  Fin.cases 0 (fun j => X (w512744 j)) a

def w015822 (k : ℕ) : Finset (Fin (k + 1) × Fin (k + 1)) := Finset.univ.filter fun p => p.1 < p.2

def w545730 (k n : ℕ) : MvPolynomial (Fin (k + n + 1)) ℤ :=
  (∏ j : Fin (k + 1), X (w512744 j)) * (∏ p ∈ w015822 k, (X (w512744 p.1) - X (w512744 p.2))) *
    ∏ i : Fin n, ∏ a : Fin (k + 2), (X (w247721 i) - w388467 a)

def w843548 (k n : ℕ) : ℕ := (k + 1) + (w015822 k).card + n * (k + 2)

theorem w183756 (k n : ℕ) : (w545730 k n).IsHomogeneous (w843548 k n) := by
  have w745081 : ∀ (i : Fin n) (a : Fin (k + 2)),
      (X (w247721 i) - w388467 a : MvPolynomial (Fin (k + n + 1)) ℤ).IsHomogeneous 1 := by
    intro i a
    refine (isHomogeneous_X _ _).sub ?_
    cases a using Fin.cases with
    | zero => exact isHomogeneous_zero _ _ _
    | succ j => exact isHomogeneous_X _ _
  have h1 := IsHomogeneous.prod (Finset.univ : Finset (Fin (k + 1))) (fun j => X (w512744 j)) (fun _ => 1)
    (fun j _ => isHomogeneous_X (R := ℤ) (w512744 (n := n) j))
  have h2 := IsHomogeneous.prod (w015822 k) (fun p => (X (w512744 p.1) - X (w512744 p.2) :
    MvPolynomial (Fin (k + n + 1)) ℤ)) (fun _ => 1) (fun p _ => (isHomogeneous_X _ _).sub (isHomogeneous_X _ _))
  have h3 := IsHomogeneous.prod (Finset.univ : Finset (Fin n)) (fun i => ∏ a : Fin (k + 2),
    (X (w247721 i) - w388467 a : MvPolynomial (Fin (k + n + 1)) ℤ)) (fun _ => k + 2)
    (fun i _ => by
      simpa using IsHomogeneous.prod (Finset.univ : Finset (Fin (k + 2))) _ (fun _ => 1) (fun a _ => w745081 i a))
  have := (h1.mul h2).mul h3
  simpa [w545730, w843548, mul_comm] using this

def w753892 {k n : ℕ} (Q : w895891 (k + n)) {d : ℕ} (w107538 : Basis (Fin d) Q.K (Derivation ℚ Q.K Q.K))
    (hg : aeval Q.x (w545730 k n) ≠ 0) : Pair where
  K := Q.K
  M := k + n
  x := Q.x
  x_zero := Q.x_zero
  x_ne := Q.x_ne
  w501751 := Q.w501751
  n := d
  w107538 := w107538
  r := 1
  g := fun _ => w545730 k n
  deg := fun _ => w843548 k n
  homogeneous := fun _ => w183756 k n
  proper := ⟨0, hg⟩

def w961394 : Prop :=
  ∀ (k n e : ℕ) (ε : ℝ), 0 < ε → ∀ P₀ : Ideal (MvPolynomial (Fin (k + 1)) ℚ), P₀.IsPrime → X 0 - 1 ∈ P₀ →
    (∀ j, X j ∉ P₀) → (∀ j l, j ≠ l → X j - X l ∉ P₀) →
    ∃ (q : MvPolynomial (Fin (k + n + 1)) ℚ) (C : ℝ), q ∉ Ideal.map (rename (w512744 (n := n))) P₀ ∧
      ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = e → ∀ ρ : Fin (k + 1) → L,
        (∀ G ∈ P₀, aeval ρ G = 0) → ∀ x : Fin n → L, aeval (w802733 ρ x) q ≠ 0 →
          ∑ i, w937487 ρ (x i) ≤ w341241 (w544684 ρ ∪ ⋃ i, w600003 ρ (x i)) +
            ε * logHeight (w802733 ρ x) + log |(discr L : ℝ)| + e * C

end w439130.w642147
