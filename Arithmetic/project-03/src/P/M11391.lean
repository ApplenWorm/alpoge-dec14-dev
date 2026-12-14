module
public import P.M22103
public import P.M99757

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial MeasureTheory

def w124021 {g : ℕ} (M : ℕ) (f : (Fin g → ℂ) → ℂ) (m : Fin g → ℤ) : ℂ :=
  ∫ x in Set.univ.pi (fun _ : Fin g => Set.Icc (0 : ℝ) 1),
    f (fun i => (M : ℂ) * x i) *
      Complex.exp (-(2 * Real.pi * Complex.I) * ∑ i, (m i : ℂ) * x i)

def w358264 (M : ℕ) {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (G : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ) : (Fin g → ℂ) → ℂ :=
  fun z => aeval (w698073 M τ z) G

def w865013 (M l : ℕ) {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (G : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ) :
    (Fin g → Fin (l * M ^ 2)) → ℂ :=
  fun a => w124021 M (w358264 M τ G) fun i => ((a i : ℕ) : ℤ)

def w239375 : Prop :=
  ∀ (g M j l : ℕ) (G : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ), 0 < M → 1 ≤ l →
    G.IsWeightedHomogeneous (w199084 g M) (j, l) → w137641 τ →
    w865013 M l τ G = 0 → w358264 M τ G = 0

def w499526 : Prop :=
  ∀ g M : ℕ, ∃ K : ℝ, ∀ j l : ℕ, 1 ≤ l →
    ∀ s : Finset (MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ),
      (∀ G ∈ s, G.IsWeightedHomogeneous (w199084 g M) (j, l)) →
      LinearIndependent ℂ (fun G : s =>
        fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // w137641 τ} => w865013 M l τ.1 G.1) →
      (s.card : ℝ) ≤ K * ((j + l + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2 + g)

def w677220 : Prop :=
  w638157 → w239375 → w499526 → w235184

end w439130.w611278
