module
public import P.M26306
public import P.M08075

@[expose] public section

noncomputable section

namespace w439130.w165611

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def w643988 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : w247009 F δ) (i : ℕ) (x : Fin 2 → F) (e : Fin 2),
    eval x (f.w014778 i e) = (f.lift^[i] x) e

def w180783 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : w247009 F δ) (i : ℕ) (e : Fin 2), (f.w014778 i e).IsHomogeneous (δ ^ i)

def w216138 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : w247009 F δ) (i : ℕ) (x : Fin 2 → AlgebraicClosure F),
    (∀ e, aeval x (f.w014778 i e) = 0) → x = 0

def w356086 : Prop :=
  ∀ (F : Type) [Field F] (U V : MvPolynomial (Fin 2) F) (D D' : ℕ), U.IsHomogeneous D → V.IsHomogeneous D' →
    (∀ x : Fin 2 → AlgebraicClosure F, aeval x U = 0 → aeval x V = 0 → x = 0) → IsRelPrime U V

def w275066 : Prop :=
  ∀ (F : Type) [Field F] (U V : MvPolynomial (Fin 2) F) (D m n : ℕ) (A : Fin n → MvPolynomial (Fin 2) F),
    U.IsHomogeneous D → V.IsHomogeneous D → IsRelPrime U V → m < D → (∀ a, (A a).IsHomogeneous m) →
      ∑ a, A a * U ^ (a : ℕ) * V ^ (n - 1 - a) = 0 → ∀ a, A a = 0

def w762108 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : w247009 F δ) (j : ℕ) (a : Fin j → Fin δ), 1 ≤ δ →
    (f.w682723 j a).IsHomogeneous (δ ^ j - 1)

def w620570 : Prop := w180783 → w762108

def w440980 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : w247009 F δ) (j : ℕ), 1 ≤ δ → LinearIndependent F (f.w682723 j)

def w346013 : Prop :=
  w180783 → w216138 → w356086 → w275066 → w762108 →
    w440980

def w660235 : Prop :=
  ∀ (F : Type) [Field F] (n : ℕ) (P : MvPolynomial (Fin 2) F) (x : Fin (n + 1) → Fin 2 → F),
    P.IsHomogeneous n → w693082 x → (∀ b, eval (x b) P = 0) → P = 0

def w905471 : Prop :=
  ∀ (F : Type) [Field F] (k : ℕ) (s : Fin k → MvPolynomial (Fin 2) F) (x : Fin k → Fin 2 → F), 1 ≤ k →
    (∀ a, (s a).IsHomogeneous (k - 1)) → LinearIndependent F s → w693082 x →
      (Matrix.of fun a b => eval (x b) (s a)).det ≠ 0

def w497563 : Prop := w660235 → w905471

end w439130.w165611
