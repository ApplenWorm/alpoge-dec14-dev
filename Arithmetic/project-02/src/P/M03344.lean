module
public import P.M95839

@[expose] public section

noncomputable section
namespace w439130.v262029.w988133.v645707.v734797
open MvPolynomial w351061 w439130.V.w618655
open Fintype (card)

def w323767 {γ ι : Type} : γ ⊕ Option ι → (γ ⊕ Unit) ⊕ ι
  | .inl j => .inl (.inl j)
  | .inr none => .inl (.inr ())
  | .inr (some i) => .inr i

def w510944 : Prop := ∀ (γ ι κ F : Type) [Fintype γ] [Fintype ι] [Fintype κ] [Field F] [CharZero F]
  (M g : ℕ) (Y : κ → MvPolynomial (γ ⊕ Option ι) ℤ) (c : γ → F), card (Option ι) ≤ M → (∀ i, v992012 g (Y i)) →
  (∃ t : ℕ, t ≤ w439130.v734797.w429958 M g ∧ w439130.v734797.w721449 (fun i => rename w323767 (Y i))
      (algebraMap F (AlgebraicClosure F) ∘ Sum.elim c fun _ => (t : F))) ∨
    ∃ P : Polynomial (MvPolynomial γ ℤ), P.natDegree ≤ w439130.v734797.w429958 M g ∧
      (∀ k, v992012 (w439130.v734797.w429958 M g) (P.coeff k)) ∧ P.map (aeval c).toRingHom ≠ 0 ∧
      ∀ y : Option ι → AlgebraicClosure F, (∀ i, aeval (Sum.elim (algebraMap F _ ∘ c) y) (Y i) = 0) →
        Polynomial.aeval (y none) (P.map (aeval c).toRingHom) = 0

def w587513 : Prop := w439130.v734797.w149990 → w510944

def w102051 : Prop := ∀ (γ ι κ F : Type) [Fintype γ] [Fintype ι] [Fintype κ] [Field F] [CharZero F] (M g : ℕ)
  (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (c : γ → F), card ι ≤ M → (∀ i, v992012 g (Y i)) →
  w439130.v734797.w721449 Y (algebraMap F (AlgebraicClosure F) ∘ c) →
  ∃ (y : ι → AlgebraicClosure F) (n : ι → ℕ) (P : ι → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)),
    (∀ i, aeval (Sum.elim (algebraMap F _ ∘ c) y) (Y i) = 0) ∧ ∀ l, n l ≤ w439130.v734797.w429958 M g ∧
      (y l = n l ∨ ((P l).natDegree ≤ w439130.v734797.w429958 M g ∧
        (∀ k, v992012 (w439130.v734797.w429958 M g) ((P l).coeff k)) ∧
        (P l).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom ≠ 0 ∧
        Polynomial.aeval (y l) ((P l).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom) = 0))

def w000508 : Prop := w510944 → w102051

def w360300 : Prop := ∀ (γ F : Type) [Fintype γ] [Field F] [NumberField F] (B : ℕ)
  (P : Polynomial (MvPolynomial γ ℤ)) (c : γ → F) (α : F), (∀ k, v992012 B (P.coeff k)) → P.map (aeval c).toRingHom ≠ 0 →
  (P.map (aeval c).toRingHom).eval α = 0 → ht α ≤ (B + 1) * (1 + ∑ j, ht (c j))

def w874358 : Prop := w102051 → w360300 → w439130.v734797.w512530

end w439130.v262029.w988133.v645707.v734797
