module
public import P.M92482
public import P.M73240

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

open w439130.w056416

def w399623 (g M : ℕ) : Prop :=
  ∃ s : Finset (w034115 g), (w666587 g M : Set (w034115 g)) =
    Submodule.span (Algebra.adjoin ℚ (Set.range (w252331 (g := g) M))) (s : Set (w034115 g))

def w555918 (g M : ℕ) : Prop :=
  Algebra.trdeg ℚ (w666587 g M) ≤ Fintype.card (w594081 g)

def w921191 (g M : ℕ) : Prop :=
  ∀ F ∈ w666587 g M, ∃ (D : ℕ) (G : ℕ → w034115 g),
    (∀ d, G d ∈ w666587 g M ∧ w912376 d (G d)) ∧ F = ∑ d ∈ Finset.range D, G d

def w906356 (g M : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (k T : ℕ) (F : ι → w034115 g) (P : w034115 g),
    (∀ i, F i ∈ w666587 g M ∧ w912376 k (F i)) → 0 < k → P ∈ w666587 g M →
    w912376 (k * T) P → (∃ C : ℝ, ∀ x : w144373 g, ‖P.1 x‖ ≤ C * ‖fun i => (F i).1 x‖ ^ T) →
    ∃ (m : ℕ) (Q : ℕ → MvPolynomial ι ℚ), (∀ j, (Q j).IsHomogeneous (j * T)) ∧
      P ^ m + ∑ j ∈ Finset.range m, MvPolynomial.aeval F (Q (m - j)) * P ^ j = 0

def w703035 (g M : ℕ) : Prop :=
  ∀ (ι : Type) (F : ι → w034115 g), (∀ i, F i ∈ w666587 g M) →
    LinearIndependent (IntermediateField.adjoin ℚ {w794249 M}) F → LinearIndependent ℂ F

def w577392 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M →
    w399623 g M ∧ w555918 g M ∧ w921191 g M ∧ w906356 g M ∧
      w703035 g M

def w096935 (g M : ℕ) : Prop :=
  w399623 g M ∧ w555918 g M ∧ w921191 g M ∧ w906356 g M ∧
    w703035 g M

end w439130.w611278
