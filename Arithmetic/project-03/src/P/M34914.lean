import P.M17244
import P.M03790
import P.M15100

namespace w595962

open w242173.K Matrix Complex w439130.w611278

variable {g M : ℕ}

def w485562 (e : Bool) (x : Fin g → ℂ) : w414299 g → ℂ
  | .inl (.inl e') => if e' = e then 1 else 0
  | .inl (.inr j) => if e then x j else 0
  | .inr p => x p.1.1 * x p.1.2

noncomputable def w393588 (e : Bool) (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (b : V (Fin g))
    (t : w414299 g) : ℂ :=
  ∑' l, w485562 e (w356441 b l) t * (ex (2 * (w356441 b l ⬝ᵥ z)) * term Ω b l)

def w971137 (c : ℂ) (B : Matrix (w414299 g) (w414299 g) ℂ) : Prop :=
  ∃ X A Y Z, B = fromBlocks (fromBlocks 1 X 0 A) Y 0 Z ∧ A.det ^ 4 = c ^ 8 ∧ Z.det ^ 4 = c ^ (8 * (g + 1))

@[ext] structure w432204 (g M : ℕ) where
  left : w529675 (Fin g) M → w529675 (Fin g) M
  right : w529675 (Fin g) M → w529675 (Fin g) M
  phase : w057356 g M → ℂ
  w088344 : Function.Surjective left
  w152155 : Function.Surjective right
  w033751 : ∀ r, phase r ^ (4 * M ^ 2) = 1
  w537560 : ∀ χ, w134742 χ → w134742 (left ∘ χ)

namespace w432204

variable (s : w432204 g M)

noncomputable def w581994 (P : w312489 g) (r : w057356 g M) : w414299 g → ℂ :=
  s.phase r • w899672 M P (r.map s.left s.right)

def w833965 (c d : ℂ) (P Q : w312489 g) : Prop := ∃ B, w971137 c B ∧
  ∀ r, w899672 M P r = (if r.isRight then d else c) • s.w581994 Q r ᵥ* B

def w891620 (P Q : w312489 g) : Prop := ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧ s.w833965 c d P Q

def v223920 : Prop :=
  (∀ P, w421579 P.1 → ∃ Q, w421579 Q.1 ∧ s.w891620 P Q) ∧ ∀ Q, w421579 Q.1 → ∃ P, w421579 P.1 ∧ s.w891620 P Q

end w432204

noncomputable def w090440 (P : w312489 g) (x : Fin g → ℝ) : ℝ := w463381 P.1 x + 2 * ∑ i, x i * (P.2 i).im

structure w757441 (M : ℕ) (P : w312489 g) : Prop where
  reduced : v354052 P.1
  w121433 : ∀ i, |(P.2 i).re| ≤ 1
  nonneg : ∀ l : Fin g → ℤ, 0 ≤ w090440 P fun i => l i / M

structure w619606 (M R : ℕ) (P : w312489 g) : Prop where
  w258963 : w034953 (1 / R) P.1
  le : ∀ l : Fin g → ℤ, (∑ i, ((l i : ℝ) / M) ^ 2) / R - R ≤ w090440 P fun i => l i / M

noncomputable def w517456 (M : ℕ) (ξ : Sym2 (Fin g) ⊕ Fin g → ℂ) : w312489 g :=
  (v348260 M (ξ ∘ .inl) + diagonal fun i => M ^ 2 * ξ (.inr i), fun i => M ^ 2 * ξ (.inr i))

noncomputable def w175881 (g M : ℕ) : Sym2 (Fin g) ⊕ Fin g →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim 0 fun _ => M ^ 2)

end w595962
