module
public import P.M36319
public import P.M48537

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

def w864747 (A : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), Module.finrank ℚ K = d →
    ∀ (m : ℕ) (c β : Fin m → K) (k : ℤ), (∀ l, β l ≠ 0) → c ≠ 0 → ∑ l, c l * β l ^ k = 0 →
      ∃ i j, i ≠ j ∧ c i ≠ 0 ∧ c j ≠ 0 ∧
        |(k : ℝ)| * w819823 ![β i / β j] ≤
          2 * ((m : ℝ) ^ 2 + 2) * ∑ l, (w819823 ![c l] + w819823 ![β l]) +
            w181555 A m d * (1 + Real.log |(discr K : ℝ)|)

def w059143 (w809109 : ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), Module.finrank ℚ K = d → ∀ γ : K, γ ≠ 0 →
    (∀ m : ℕ, 0 < m → γ ^ m ≠ 1) → 1 ≤ (w809109 d : ℝ) * w819823 ![γ]

def w642778 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (e : ℕ) (P : Polynomial K), P.natDegree ≤ e → ∀ k : ℤ,
    w819823 ![P.eval (k : K)] ≤ w819823 (fun j : Fin (e + 1) => P.coeff j) +
      e * Real.log (|(k : ℝ)| + 1) + Real.log ((e : ℝ) + 1)

def w009082 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (α : Fin n → K) (l : Fin n), w819823 ![α l] ≤ w819823 α

def w914129 : Prop :=
  ∀ u a b : ℝ, 0 ≤ u → 0 ≤ b → u ≤ a + b * Real.log (u + 1) → u ≤ 2 * a + b ^ 2

def w710467 (A : ℕ → ℕ → ℕ → ℕ) (w809109 : ℕ → ℕ) (n e d : ℕ) : ℕ :=
  2 * w809109 d * (2 * (n ^ 2 + 2) * (n + 1 + n * e) + w181555 A n d) + (w809109 d * (2 * (n ^ 2 + 2) * n * e)) ^ 2

end w439130.v447140.v804606
