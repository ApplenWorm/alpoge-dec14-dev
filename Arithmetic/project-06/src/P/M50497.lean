module
public import P.M18555
public import P.M37195

@[expose] public section

noncomputable section

namespace w439130.w290523.w451509

open w351061 w439130.w165611 IsDedekindDomain NumberField Real Module Height

def w630997 (E C : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, ∃ (G : MvPolynomial (Fin 3) ℤ) (w : ℕ), G ≠ 0 ∧ w ≤ E m ∧
    G.IsWeightedHomogeneous ![2, 3, 4] w ∧ ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      y ^ 2 = x ^ 3 + a * x + b → MvPolynomial.eval ![x, y, a] G ≠ 0 →
        |(x : ℝ)| ^ (1 / 2 : ℝ) * max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (1 / 6 : ℝ) ≤
          (C m : ℝ) * |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| ^ (1 + 1 / ((m : ℝ) + 1))

def w766010 (E C : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, ∃ (G : MvPolynomial (Fin 3) ℤ) (w : ℕ), G ≠ 0 ∧ w ≤ E m ∧
    G.IsWeightedHomogeneous ![2, 3, 4] w ∧ ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      y ^ 2 = x ^ 3 + a * x + b → MvPolynomial.eval ![x, y, a] G ≠ 0 →
        |(x : ℝ)| ≤ (C m : ℝ) * max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (5 / 3 + 1 / ((m : ℝ) + 1))

def w145331 (m : ℕ) : ℕ := 151200 * m + 302399

def w631452 (E : ℕ → ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ d ∈ Finset.range 25, 24 * E d (w145331 m)

def w139132 (C : ℕ → ℕ → ℕ) (m : ℕ) : ℕ :=
  3 ^ (2 * (10 + ∑ d ∈ Finset.range 25, (C d (w145331 m) + d ^ 3 + d ^ 2)))

def w395700 (E : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ := w631452 (fun d n => 4 * E 5 d n) m

def w051666 (C : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ := w139132 (C 5) m

def w413171 (E : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ := w395700 E (2 * m + 1)

def w194488 (C : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ := 923521 * w051666 C (2 * m + 1) ^ 2

end w439130.w290523.w451509
