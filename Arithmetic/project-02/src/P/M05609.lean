module
public import P.M07399
public import P.M51105

@[expose] public section

noncomputable section

namespace w439130.w290523.w451509.v686540

open w351061 w439130.w165611 IsDedekindDomain NumberField Real Module Height MvPolynomial

def w661807 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

def w294361 (E C : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, ∃ (G : MvPolynomial (Fin 3) ℤ) (w : ℕ), G ≠ 0 ∧ w439130.V.w618655.v992012 (E m) G ∧ w ≤ E m ∧
    G.IsWeightedHomogeneous ![2, 3, 4] w ∧ ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      y ^ 2 = x ^ 3 + a * x + b → MvPolynomial.eval ![x, y, a] G ≠ 0 →
        |(x : ℝ)| ^ (1 / 2 : ℝ) * max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (1 / 6 : ℝ) ≤
          (C m : ℝ) * |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| ^ (1 + 1 / ((m : ℝ) + 1))

def w956810 (E C : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, ∃ (G : MvPolynomial (Fin 3) ℤ) (w : ℕ), G ≠ 0 ∧ w439130.V.w618655.v992012 (E m) G ∧ w ≤ E m ∧
    G.IsWeightedHomogeneous ![2, 3, 4] w ∧ ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      y ^ 2 = x ^ 3 + a * x + b → MvPolynomial.eval ![x, y, a] G ≠ 0 →
        |(x : ℝ)| ≤ (C m : ℝ) * max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (5 / 3 + 1 / ((m : ℝ) + 1))

def w434827 (g : ℕ) : ℕ := g * (g + 3)

def w038459 (g : ℕ) : ℕ := 108 * g + 3

def w247727 (E : ℕ → ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ d ∈ Finset.range 25, w038459 (E d (w145331 m))

def w234691 (E : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ :=
  w247727 (fun d n => w434827 (E 5 d n)) m

def w065978 (E : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ := w234691 E (2 * m + 1)

end w439130.w290523.w451509.v686540
