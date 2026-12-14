module
public import P.M95130

@[expose] public section

noncomputable section

namespace w387988.w703637

open Polynomial Finset

def w074685 (k : ℕ) (m : ℤ) : Prop := m ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ k ∣ m

section w462979

variable {n : ℕ}

def w019881 (F : MvPolynomial (Fin n) ℤ) (q : ℕ) : ℕ :=
  #{x ∈ Icc (0 : Fin n → ℤ) (fun _ => (q : ℤ) - 1) | (q : ℤ) ∣ MvPolynomial.eval x F}

def w008802 (F : MvPolynomial (Fin n) ℤ) (k p : ℕ) : ℝ :=
  1 - (w019881 F (p ^ k) : ℝ) / (p : ℝ) ^ (k * n)

def w659851 (F : MvPolynomial (Fin n) ℤ) (k z : ℕ) : ℝ :=
  ∏ p ∈ (range (z + 1)).filter Nat.Prime, w008802 F k p

def w491412 (F : MvPolynomial (Fin n) ℤ) (k : ℕ) : ℝ :=
  ⨅ z : ℕ, w659851 F k z

open scoped Classical in
def w485428 (F : MvPolynomial (Fin n) ℤ) (k : ℕ) (a b : Fin n → ℤ) : ℕ :=
  #{x ∈ Icc a b | w074685 k (MvPolynomial.eval x F)}

open scoped Classical in
def w384475 (F : MvPolynomial (Fin n) ℤ) (z : ℕ) (a b : Fin n → ℤ) : ℕ :=
  #{x ∈ Icc a b | ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ MvPolynomial.eval x F}

def w915541 (X η : ℝ) (a b : Fin n → ℤ) : Prop :=
  ∀ i, -X ≤ (a i : ℝ) ∧ (b i : ℝ) ≤ X ∧ X ^ η ≤ ((b i - a i : ℤ) : ℝ)

def w658000 (F : MvPolynomial (Fin n) ℤ) (k : ℕ) : Prop :=
  ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ X₀ : ℝ, ∀ X ≥ X₀, ∀ a b : Fin n → ℤ, w915541 X η a b →
    |(w485428 F k a b : ℝ) - w491412 F k * #(Icc a b)| ≤ δ * #(Icc a b)

def w791867 (F : MvPolynomial (Fin n) ℤ) : Prop :=
  ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ z : ℕ, ∃ X₀ : ℝ, ∀ X ≥ X₀, ∀ a b : Fin n → ℤ,
    w915541 X η a b → (w384475 F z a b : ℝ) ≤ δ * #(Icc a b)

end w462979

def w451477 (f : ℤ[X]) : MvPolynomial (Fin 1) ℤ :=
  Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) f

def w073897 (f : ℤ[X]) (q : ℕ) : ℕ :=
  #{m ∈ range q | (q : ℤ) ∣ f.eval ((m : ℕ) : ℤ)}

def w378734 (f : ℤ[X]) (k : ℕ) : ℝ :=
  ⨅ z : ℕ, ∏ p ∈ (range (z + 1)).filter Nat.Prime,
    (1 - (w073897 f (p ^ k) : ℝ) / (p : ℝ) ^ k)

open scoped Classical in
def w240557 (f : ℤ[X]) (k N H : ℕ) : ℕ :=
  #{m ∈ Ioc (N : ℤ) (N + H) | w074685 k (f.eval m)}

def w094732 (f : ℤ[X]) (k : ℕ) : Prop :=
  ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ N₀ : ℕ, ∀ N H : ℕ, N₀ ≤ N → (N : ℝ) ^ η ≤ H → H ≤ N →
    |(w240557 f k N H : ℝ) - w378734 f k * H| ≤ δ * H

open scoped Classical in
def w431652 (f : ℤ[X]) : Prop :=
  ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ z : ℕ, ∃ X₀ : ℝ, ∀ X ≥ X₀, ∀ (a : ℤ) (H : ℕ),
    -X ≤ (a : ℝ) → (a : ℝ) + H ≤ X → X ^ η ≤ H →
      (#{m ∈ Ioc a (a + H) | ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ f.eval m} : ℝ) ≤ δ * H

end w387988.w703637
