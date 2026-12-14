module
public import P.M48537
public import P.M41196

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def w650675 (a x : Fin n → K) : Fin (n + 1) → K := Fin.cons (-1) fun i => a i * x i

def w122777 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (T : Finset (FinitePlace K)) (a x : Fin n → K),
    (∀ i, w610528 T (x i)) → ∑ i, a i * x i = 1 →
    (∀ I : Finset (Fin n), I.Nonempty → ∑ i ∈ I, a i * x i ≠ 0) →
      w820413 (w650675 a x) ∧
      w655385 (w650675 a x) ≤ Real.log (w285502 T) / (Module.finrank ℚ K : ℝ) + 2 * n * w819823 a ∧
      w819823 x ≤ v818239 (w650675 a x) + n * w819823 a

def w902394 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a x : Fin 1 → K), a 0 * x 0 = 1 → w819823 x ≤ w819823 a

def w430728 : Prop :=
  ∀ (n : ℕ) (a : Fin (n + 1) → ℤ), Finset.univ.gcd a = 1 → (∀ i, a i ≠ 0) →
    v818239 (fun i => (a i : ℚ)) = Real.log (w646365 a) ∧
    w655385 (fun i => (a i : ℚ)) ≤ Real.log (w182909 (∏ j, (a j).natAbs)) ∧
    (1 : ℝ) ≤ w182909 (∏ j, (a j).natAbs) ∧ ∀ i, |(a i : ℝ)| ≤ w646365 a

def w418874 : Prop :=
  (∀ a : Fin 2 → ℤ, a 0 + a 1 = 0 → Finset.univ.gcd a = 1 → ∀ i, |a i| = 1) ∧
    Real.log |(discr ℚ : ℝ)| = 0

def w506506 (A : ℕ → ℕ → ℕ → ℕ) (n d : ℕ) : ℕ :=
  A n d 0 + (n.choose 2 + 1) * (2 * n + 1) + n + 1

def w616419 (A : ℕ → ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  2 * A n 1 0 + n.choose 2 + 1

end w439130.v447140.v804606
