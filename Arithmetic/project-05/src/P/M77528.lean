module
public import P.M24409
public import P.M24760

@[expose] public section

noncomputable section

namespace w387988.w206840

open w351061 w439130.V.w618655 w533159

section Metric

variable {α : Type} [PseudoMetricSpace α]

def w118625 {n : ℕ} (g : ℕ) (S : Set α) (p : Fin n → α) : Prop :=
  Function.Injective p ∧ (∀ i, p i ∈ S) ∧ ∀ i j, w024773 g (p i) (p j)

def w166672 {n : ℕ} (b : ℕ) (T : Set α) (p : Fin n → α) : Prop :=
  ∀ z ∈ T, ∀ i, w024773 b z (p i)

def w506169 (n g b : ℕ) (S Γ : Set α) : Prop :=
  ∀ (u : Fin n → α) (w : Fin 5 → α), w118625 g (S ∩ Γ) u → Function.Injective w →
    (∀ j, w j ∈ S \ Γ) → w166672 g (Set.range w) u → w166672 b (S ∩ Γ) u

end Metric

def w330820 (Γ : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ Γ = w195465 a b c) ∨
    ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r ∧ Γ = Metric.sphere c r

def w387536 (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2)))
    (p : Fin 20 → EuclideanSpace ℝ (Fin 2)) : Prop :=
  w377823 S ∧ w118625 g S p ∧ ¬ Collinear ℝ {p 0, p 1, p 2}

def w246719 (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))), w377823 S → ∀ a b c : ℝ,
    (a ≠ 0 ∨ b ≠ 0) → w506169 2 g (B g) S (w195465 a b c)

def w189150 (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))), w377823 S →
    ∀ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r →
      w506169 3 g (B g) S (Metric.sphere c r)

def w314192 (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) (p : Fin 20 → EuclideanSpace ℝ (Fin 2)),
    w387536 g S p → w166672 (B g) S p ∨ ∃ Γ, w330820 Γ ∧
      (∃ e : Fin 3 ↪ Fin 20, ∀ k, p (e k) ∈ Γ) ∧ w166672 (B g) (S \ Γ) p

def w740339 (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) (p : Fin 20 → EuclideanSpace ℝ (Fin 2)),
    w387536 g S p → (∃ Γ, w330820 Γ ∧ (S \ Γ).encard ≤ 4) ∨ w166672 (B g) S p

def w733564 (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) (p : Fin 20 → EuclideanSpace ℝ (Fin 2)),
    w387536 g S p →
      (∃ Γ, w330820 Γ ∧ (S \ Γ).encard ≤ 4 ∧ w166672 (B g) (S \ Γ) p) ∨
        w166672 (B g) S p

def w448471 (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) (p : Fin 20 → EuclideanSpace ℝ (Fin 2)),
    w387536 g S p → (∃ Γ, w330820 Γ ∧ (S \ Γ).encard ≤ 4) ∨ S.encard ≤ B g

def w713028 (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) (p : Fin 20 → EuclideanSpace ℝ (Fin 2)),
    w387536 g S p → ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ B g ∧
      ∀ z ∈ S, MvPolynomial.eval (fun i => z i) P = 0

def w652593 (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) (p : Fin 20 → EuclideanSpace ℝ (Fin 2)),
    w387536 g S p → ∀ (x : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ), 0 < ρ →
      ∃ y, Metric.ball y (ρ / (B g + 1)) ⊆ Metric.ball x ρ \ S

def w302304 (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Fin 4 → ℚ × ℚ), Function.Injective P →
    (∀ i, w684569 g (P i).1 ∧ w684569 g (P i).2) → ∀ x y : ℚ,
      (∀ i, ∃ t : ℚ, (x - (P i).1) ^ 2 + (y - (P i).2) ^ 2 = t ^ 2) → w536890 (B g) ![x, y]

def w719882 (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Fin 4 → ℚ × ℚ), Function.Injective P → w309852 P →
    (∀ i, w684569 g (P i).1 ∧ w684569 g (P i).2) → ∀ x y : ℝ,
      (∀ i, ∃ t : ℚ, (x - (P i).1) ^ 2 + (y - (P i).2) ^ 2 = (t : ℝ) ^ 2) →
        w536890 (B g) ![x, y]

def w870626 (b : ℕ) : Prop :=
  ∀ x y : ℝ, (∃ t : ℚ, x ^ 2 + y ^ 2 = (t : ℝ) ^ 2) →
    (∃ t : ℚ, (x - 1) ^ 2 + y ^ 2 = (t : ℝ) ^ 2) → (∃ t : ℚ, x ^ 2 + (y - 1) ^ 2 = (t : ℝ) ^ 2) →
      (∃ t : ℚ, (x - 1) ^ 2 + (y - 1) ^ 2 = (t : ℝ) ^ 2) → w536890 b ![x, y]

def w975576 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ := w128037 (w034933 A) 12

end w387988.w206840
