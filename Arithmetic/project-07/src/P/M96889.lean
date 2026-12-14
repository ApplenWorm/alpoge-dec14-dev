module
public import P.M71087

@[expose] public section

noncomputable section

namespace w439130.w584307

open Polynomial Real Module

def v319926 (q : ℤ[X]) : ℕ := q.support.sup fun i => (q.coeff i).natAbs

def v225605 (γ : Matrix (Fin 2) (Fin 2) ℤ) (n : ℕ) (q : ℤ[X]) : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.aeval (fun k : Fin 2 => MvPolynomial.C (γ k 0) * MvPolynomial.X 0 +
    MvPolynomial.C (γ k 1) * MvPolynomial.X 1) (q.homogenize n)

def w028890 (n : ℕ) (p q : ℤ[X]) : Prop :=
  ∃ γ : Matrix (Fin 2) (Fin 2) ℤ, IsUnit γ.det ∧ v225605 γ n p = q.homogenize n

def w632150 (n : ℕ) (C e : ℝ) : Prop :=
  ∀ p : ℤ[X], p.natDegree = n → p.discr ≠ 0 →
    ∃ q : ℤ[X], q.natDegree ≤ n ∧ w028890 n p q ∧ (v319926 q : ℝ) ≤ C * |(p.discr : ℝ)| ^ e

def w120715 : Prop := ∀ n : ℕ, 2 ≤ n → ∃ C e : ℝ, w632150 n C e

def w909717 : Prop :=
  ∃ C e : ℕ → ℕ, Computable C ∧ Computable e ∧ ∀ n : ℕ, 2 ≤ n → w632150 n (C n) (e n)

def w905247 {K : Type} [Field K] (p : ℤ[X]) {n : ℕ} (α : Fin n → K) : Prop :=
  p.map (Int.castRingHom K) = C (p.leadingCoeff : K) * ∏ i, (X - C (α i))

def w546613 {K : Type} [Field K] (a b c d : K) : K := (a - c) * (b - d) / ((a - d) * (b - c))

def w947308 : Prop :=
  ∀ (p : ℤ[X]) (n : ℕ) (L : Type) [Field L] [NumberField L] (α : Fin n → L),
    p ≠ 0 → p.discr ≠ 0 → w905247 p α → IntermediateField.adjoin ℚ (Set.range α) = ⊤ →
      log |(NumberField.discr L : ℝ)| ≤
        finrank ℚ L * (1 + 2 * log (finrank ℚ L)) * log |(p.discr : ℝ)|

def w095569 {n : ℕ} (α : Fin n → ℂ) (c : Fin n → ℝ) (x y : ℝ) : ℝ :=
  ∑ i, c i * ‖(x : ℂ) - α i * y‖ ^ 2

def w591017 {n : ℕ} (α : Fin n → ℂ) (c : Fin n → ℝ) : ℝ :=
  (∑ i, c i) * (∑ i, c i * ‖α i‖ ^ 2) - (∑ i, c i * (α i).re) ^ 2

def w176423 {n : ℕ} (α : Fin n → ℂ) (c : Fin n → ℝ) (i j : Fin n) : ℝ :=
  c i * c j * ‖α i - α j‖ ^ 2

def w494993 {n : ℕ} (α : Fin n → ℂ) (c : Fin n → ℝ) : ℝ :=
  w591017 α c ^ (n * (n - 1) / 2) / ∏ i, ∏ j ∈ Finset.Ioi i, w176423 α c i j

def w136793 (n : ℕ) (M D : ℝ) : ℝ :=
  3 ^ n * (|D| * ((n : ℝ) ^ 2 * exp (4 * M)) ^ (n * (n - 1) / 2)) ^ (1 / ((n : ℝ) - 2))

def w215391 (n : ℕ) (A : ℝ) : ℝ :=
  2 * n * (n - 1) / ((n : ℝ) - 2) * (n.factorial * (2 + A * n.factorial * (1 + 2 * log n.factorial)))
    + 1 / ((n : ℝ) - 2)

def w041594 (n : ℕ) (A : ℝ) : ℝ :=
  3 ^ n * (n : ℝ) ^ ((n : ℝ) * (n - 1) / (n - 2)) *
    exp (2 * n * (n - 1) / ((n : ℝ) - 2) * (n.factorial * A))

end w439130.w584307
