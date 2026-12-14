import P.M06603

noncomputable section

namespace w439130.v861911.v084879

open NumberField Height MvPolynomial Module

def w023032 {F : Type} [Field F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) (p : Fin 3 × Fin 3) :
    MvPolynomial (Fin 3) F :=
  pderiv p.1 G * (if p.1 ∈ Λ then X p.1 else 1) * X p.2 ^ (Λ.erase p.1).card

def w132806 : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) (z : Fin 3 → F) (q : ℕ)
    (y : Fin q → Fin 3 → F), G.IsHomogeneous N → w778724 Λ G → eval z G = 0 →
    (∀ j, v864413 (fun _ : Unit => G) z (y j)) → LinearIndependent F (Fin.cons z y : Fin (q + 1) → Fin 3 → F) →
    q ≤ 1

def w090265 : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) (z y : Fin 3 → F),
    G.IsHomogeneous N → w778724 Λ G → eval z G = 0 → v864413 (fun _ : Unit => G) z y →
    LinearIndependent F ![z, y] → ∃ c : F, c ≠ 0 ∧ crossProduct z y = c • fun i => eval z (pderiv i G)

def w478543 : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] [CharZero F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F), 0 < N →
    G.IsHomogeneous N → w778724 Λ G → (∀ p, (w023032 Λ G p).IsHomogeneous (N - 1 + Λ.card)) ∧
      ∀ t : Fin 3 → AlgebraicClosure F, (∀ p, aeval t (w023032 Λ G p) = 0) → t = 0

def w151402 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) (z y : Fin 3 → F) (c : F),
    c ≠ 0 → (∀ l ∈ Λ, z l ≠ 0) → crossProduct z y = c • (fun i => eval z (pderiv i G)) →
    logHeight (fun p => eval z (w023032 Λ G p)) ≤ w836256 (Λ : Set (Fin 3)) z (fun _ : Fin 1 => y)

def w148447 : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] [NumberField F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F), 0 < N →
    G.IsHomogeneous N → w913095 (w023032 Λ G) ≤ w913095 (fun _ : Unit => G) + finrank ℚ F * Real.log N

def w248077 : Prop :=
  w118874 → w132806 → w090265 → w478543 → w151402 → w148447 → w159059

end w439130.v861911.v084879
