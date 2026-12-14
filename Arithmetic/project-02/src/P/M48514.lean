import P.M49248
import P.M93876

noncomputable section

namespace w439130.w034418.v610620

open w902588 IntermediateField Module
open scoped NNReal

def v510590 {ι M : Type} [Field M] (a : ι → M) (s : Finset ι) (v : Valuation M ℝ≥0) : ℝ :=
  Real.log (size (fun i => v (a i)) s)

section
variable (F : Type) {M : Type} [Field F] [Field M] [Algebra F M]

def w072862 (v : Valuation M ℝ≥0) : Prop := ∀ c, c ≠ 0 → v (algebraMap F M c) = 1

def w950745 (φ : Valuation M ℝ≥0 → ℝ) : Set M := {f | ∀ v, w072862 F v → (v f : ℝ) ≤ Real.exp (φ v)}

def w618655 : Set (Valuation M ℝ≥0 → ℝ) := {φ | ∃ f, f ≠ 0 ∧ f ∈ w950745 F φ}

def v753664 (S : Set M) (d : ℕ) : Prop := ∃ f : Fin d → M, (∀ i, f i ∈ S) ∧ LinearIndependent F f

def w964388 (S : Set M) (d : ℕ) : Prop := ∀ e, v753664 F S e → e ≤ d

def w898903 (A : Finset M) : Prop := Algebra.IsAlgebraic (adjoin F (A : Set M)) M

def Cone : Set (Valuation M ℝ≥0 → ℝ) := {φ | ∃ A, w898903 F A ∧ v510590 id A = φ}

structure w870640 {σ : Type} (x : σ → M) : Prop where
  free : AlgebraicIndependent F x
  fin : FiniteDimensional (adjoin F (Set.range x)) M

structure v893965 {σ : Type} (x : σ → M) : Prop where
  free : AlgebraicIndependent F x
  top : adjoin F (Set.range x) = ⊤

def w705495 (η : Finset M → ℝ) : Prop := ∃ (L Ω : Type) (_ : Field L) (_ : Field Ω) (_ : Algebra L Ω) (t : Ω)
  (i : M →+* Ω), v696127 L t ∧ (∀ c, ∃ l, i (algebraMap F M c) = algebraMap L Ω l) ∧ η = ht L t i

def v957260 {σ : Type} (x : σ → M) : ℕ := finrank (adjoin F (Set.range x)) M

def w923689 (m : ℕ) (X : Finset M) : Prop := ∀ φ d, v753664 F (w950745 F φ) d → ∀ p₀ : ℕ, ∃ p ≥ p₀,
  v753664 F (w950745 F (p • (φ + v510590 id X))) (d * p ^ m)

structure w647463 {r : ℕ} (I : (Fin (r + 1) → Finset M) → ℕ) : Prop where
  symm : ∀ (σ : Equiv.Perm (Fin (r + 1))) A, I (A ∘ σ) = I A
  pos : ∀ A, (∀ j, w898903 F (A j)) → 0 < I A
  w482450 : ∀ A : Fin r → Finset M, (∀ j, w898903 F (A j)) → ∃ (η : Finset M → ℝ) (γ : ℝ), w705495 F η ∧ 0 < γ ∧
    ∀ B, w898903 F B → (I (Fin.cons B A) : ℝ) = γ * η B
  upper : ∀ A, w898903 F A → ∀ n : ℕ, w964388 F (w950745 F (n • v510590 id A)) (I (fun _ => A) * (n + (r + 1)).choose (r + 1))
  cut : ∀ A B, w898903 F A → w898903 F B → ∀ (n : ℕ) φ d, φ ≤ n • v510590 id A → w964388 F (w950745 F (φ - v510590 id B)) d →
    w964388 F (w950745 F φ) (d + I (Fin.cons B fun _ => A) * (n + r).choose r)
  low : ∀ A, w898903 F A → ∃ c : ℕ, ∀ n : ℕ,
    v753664 F (w950745 F ((n + c) • v510590 id A)) (I (fun _ => A) * (n + (r + 1)).choose (r + 1))

end

def v749107 {ι M E : Type} [Field M] [Field E] [Algebra M E] {m : ℕ} (W : Fin m × ι → E) (a : ι → M)
    (A : Fin m → Finset ι) : Fin m × ι ⊕ Fin m → E :=
  Sum.elim W fun j => ∑ i ∈ A j, W (j, i) * algebraMap M E (a i)

def w332009 (p : ∀ (F M E : Type) [Field F] [Field M] [Field E] [Algebra F M] [Algebra M E] [Algebra F E]
    [IsScalarTower F M E], Prop) : Prop :=
  ∀ (F M E : Type) [Field F] [Field M] [Field E] [Algebra F M] [Algebra M E] [Algebra F E] [IsScalarTower F M E],
    p F M E

section
variable {G : Type} [AddCommGroup G] (C w351783 : Set G)

structure v144735 : Prop where
  w947723 : ∀ A ∈ C, ∀ B ∈ C, A + B ∈ C
  sub : C ⊆ w351783
  zero : 0 ∈ w351783
  w046127 : ∀ A ∈ w351783, ∀ B ∈ w351783, A + B ∈ w351783

structure Inter {r : ℕ} (I : (Fin (r + 1) → G) → ℝ) : Prop extends v144735 C w351783 where
  symm : ∀ (σ : Equiv.Perm (Fin (r + 1))) A, I (A ∘ σ) = I A
  pos : ∀ A, (∀ j, A j ∈ C) → 0 < I A
  add : ∀ A : Fin r → G, (∀ j, A j ∈ C) → ∀ B ∈ C, ∀ B' ∈ C,
    I (Fin.cons (B + B') A) = I (Fin.cons B A) + I (Fin.cons B' A)
  mono : ∀ A : Fin r → G, (∀ j, A j ∈ C) → ∀ B ∈ C, ∀ B' ∈ C, B' - B ∈ w351783 → I (Fin.cons B A) ≤ I (Fin.cons B' A)

structure w571574 {m : ℕ} (I : (Fin m → G) → ℝ) : Prop where
  add : ∀ A, (∀ j, A j ∈ C) → ∀ j, ∀ B ∈ C, ∀ B' ∈ C,
    I (Function.update A j (B + B')) = I (Function.update A j B) + I (Function.update A j B')
  mono : ∀ A A', (∀ j, A j ∈ C) → (∀ j, A' j ∈ C) → (∀ j, A' j - A j ∈ w351783) → I A ≤ I A'
  hom : ∀ A, (∀ j, A j ∈ C) → ∀ a : Fin m → ℕ, (∀ j, 0 < a j) → I (fun j => a j • A j) = (∏ j, (a j : ℝ)) * I A

structure Pair (r : ℕ) (l : G → G → ℝ) : Prop extends v144735 C w351783 where
  pos : ∀ A ∈ C, ∀ B ∈ C, 0 < l A B
  add : ∀ A ∈ C, ∀ B ∈ C, ∀ B' ∈ C, l A (B + B') = l A B + l A B'
  mono : ∀ A ∈ C, ∀ A' ∈ C, ∀ B ∈ C, ∀ B' ∈ C, A' - A ∈ w351783 → B' - B ∈ w351783 → l A B ≤ l A' B'
  hom : ∀ A ∈ C, ∀ B ∈ C, ∀ a b : ℕ, 0 < a → 0 < b → l (a • A) (b • B) = a ^ r * b * l A B
  lower : ∀ A ∈ C, ∀ B ∈ C, l A A + (r + 1) * l A B ≤ l (A + B) (A + B)
  upper : ∀ A ∈ C, ∀ B ∈ C, ∀ Q ∈ C, ∀ N ∈ C, ∀ a : ℕ, a • Q - A ∈ w351783 → Q - B ∈ w351783 →
    (a + 1) * (l (A + B) N - l A N) ≤ r * (a + 1) ^ r * l Q N

structure w178017 (r : ℕ) (l : G → G → ℝ) (X : G) : Prop extends Pair C w351783 r l where
  mem : X ∈ C
  dom : ∀ A ∈ C, ∀ B ∈ C, ∃ c : ℕ, c • A - B ∈ w351783
  w907786 : ∀ A ∈ C, ∀ B ∈ C, ∀ θ : ℝ, 0 ≤ θ → θ < l A A - (r + 1) * l A B → ∀ n₀ : ℕ, ∃ n ≥ n₀, n • (A - B) ∈ w351783 ∧
    ∃ A' ∈ C, n • (A - B) + X - A' ∈ w351783 ∧ θ * n ^ (r + 1) ≤ l A' A'

end

end w439130.w034418.v610620
