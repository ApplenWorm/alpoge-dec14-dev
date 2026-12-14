module
public import P.M35908

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

def w199084 (g M : ℕ) : w935068 g M ⊕ w935068 g M → ℕ × ℕ :=
  Sum.elim (fun _ => (1, 0)) (fun _ => (0, 1))

def w698073 (M : ℕ) {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    w935068 g M ⊕ w935068 g M → ℂ :=
  Sum.elim (w453003 M τ) fun c => w304546 M τ z c

def w235184 : Prop :=
  ∀ g M : ℕ, ∃ K : ℝ, ∀ j l : ℕ,
    ∀ s : Finset (MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ),
      (∀ G ∈ s, G.IsWeightedHomogeneous (w199084 g M) (j, l)) →
      LinearIndependent ℂ (fun G : s =>
        fun p : {τ : Matrix (Fin g) (Fin g) ℂ // w137641 τ} × (Fin g → ℂ) =>
          aeval (w698073 M p.1.1 p.2) G.1) →
      (s.card : ℝ) ≤ K * ((j + l + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2 + g)

def w785172 : Prop :=
  w235184 → w808318

end w439130.w611278
