module
public import P.M34407

@[expose] public section

noncomputable section
namespace w439130.v262029.w374723.v074912
open MvPolynomial w439130.V.w618655 w439130.V.w618655.v074912

variable {ι : Type} [DecidableEq ι]

def w764712 (T : Finset ι) : Option ι → {i // i ∉ T} ⊕ Option T
  | none => .inr none
  | some i => if hi : i ∈ T then .inr (some ⟨i, hi⟩) else .inl ⟨i, hi⟩

def w247467 (T : Finset ι) (W : MvPolynomial (Option ι) ℤ) :
    MvPolynomial {i // i ∉ T} (MvPolynomial (Option T) ℤ) :=
  sumAlgEquiv ℤ _ _ (rename (w764712 T) W)

def w981541 (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ) : Matrix {i // i ∉ T} {i // i ∉ T} (MvPolynomial ι ℤ) :=
  Matrix.of fun i j => pderiv (j : ι) (ρ i)

end w439130.v262029.w374723.v074912

namespace w439130.v262029.w374723.v074912
open MvPolynomial w439130.V.w618655 w439130.V.w618655.v074912

def w945950 : Prop := ∀ (ι F : Type) [Fintype ι] [DecidableEq ι] [Field F] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (x : ι → F), w991101 T ρ x → aeval x (w981541 T ρ).det ≠ 0

def w038262 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ),
  ∃ D : {i // i ∉ T} → Derivation ℤ (MvPolynomial ι ℤ) (MvPolynomial ι ℤ),
    ∀ k j, D k (ρ j) = if k = j then (w981541 T ρ).det else 0

def w058201 : Prop := ∀ (S F N : Type) [CommRing S] [Field F] [CharZero F] [Fintype N] [DecidableEq N]
  (φ : S →+* F) (z : N → S) (d : S) (D : N → Derivation ℤ S S) (P : MvPolynomial N S) (β : N →₀ ℕ),
  (∀ j, φ (z j) = 0) → φ d ≠ 0 → (∀ k j, D k (z j) = if k = j then d else 0) → eval z P = 0 →
    (∀ β' ∈ P.support, β.degree ≤ β'.degree) → φ (P.coeff β) = 0

def w365717 : Prop := ∀ (ι : Type) [DecidableEq ι] (T : Finset ι) (W : MvPolynomial (Option ι) ℤ) (g : ℕ),
  W ≠ 0 → v992012 g W → ∃ β : {i // i ∉ T} →₀ ℕ, (w247467 T W).coeff β ≠ 0 ∧ v992012 g ((w247467 T W).coeff β) ∧
    ∀ β' ∈ (w247467 T W).support, β.degree ≤ β'.degree

def w377930 : Prop := ∀ (ι : Type) [DecidableEq ι] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
  (h : MvPolynomial ι ℤ) (W : MvPolynomial (Option ι) ℤ),
  eval (fun j : {i // i ∉ T} => ρ j) (map (aeval fun o : Option T => o.elim h fun t => X (t : ι)).toRingHom (w247467 T W)) =
    aeval (fun o : Option ι => o.elim h fun i => if i ∈ T then X i else ρ i) W

def w049744 : Prop := w945950 → w038262 → w058201 → w365717 →
  w377930 → w560482

end w439130.v262029.w374723.v074912
