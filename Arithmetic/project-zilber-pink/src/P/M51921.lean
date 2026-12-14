module
public import P.M16508

@[expose] public section

noncomputable section

namespace w439130.w642147.w451509.v861911

open MvPolynomial NumberField w439130.w642147

abbrev w962807 (k n : ℕ) (T : Finset (Fin (k + 1))) : Type := T ⊕ Fin n

abbrev w611984 (k n : ℕ) (T : Finset (Fin (k + 1))) : Type := {b : Fin (k + 1) // b ∉ T} ⊕ (Fin n × Fin (k + 2))

abbrev v209447 (k n : ℕ) (T : Finset (Fin (k + 1))) : Type := w962807 k n T ⊕ w611984 k n T

def w518154 {k : ℕ} (n : ℕ) (T : Finset (Fin (k + 1))) (b : Fin (k + 1)) : v209447 k n T :=
  if h : b ∈ T then .inl (.inl ⟨b, h⟩) else .inr (.inl ⟨b, h⟩)

def w206035 {k : ℕ} (n : ℕ) (T : Finset (Fin (k + 1))) (a : Fin (k + 2)) : MvPolynomial (v209447 k n T) ℤ :=
  Fin.cases 0 (fun j => X (w518154 n T j)) a

def w665232 {k n : ℕ} (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ) :
    w611984 k n T → MvPolynomial (v209447 k n T) ℤ
  | .inl b => rename (w518154 n T) (E b.1)
  | .inr p => X (.inr (.inr p)) - X (.inl (.inr p.1)) + w206035 n T p.2

def w515614 {k n : ℕ} {L : Type} [Field L] (T : Finset (Fin (k + 1))) (ρ : Fin (k + 1) → L)
    (x : Fin n → L) : v209447 k n T → L
  | .inl (.inl t) => ρ t
  | .inl (.inr i) => x i
  | .inr (.inl b) => ρ b
  | .inr (.inr p) => x p.1 - v852754 ρ p.2

def w482464 {k n : ℕ} (T : Finset (Fin (k + 1))) (a : Fin n → Fin (k + 2)) : w962807 k n T → v209447 k n T
  | .inl t => .inl (.inl t)
  | .inr i => .inr (.inr (i, a i))

open Classical in
def w303305 {k n : ℕ} {L : Type} [Field L] [NumberField L] {T : Finset (Fin (k + 1))}
    (u : w962807 k n T → L) (w : FinitePlace L) : ℝ :=
  if ∃ s, w (u s) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0

end w439130.w642147.w451509.v861911
