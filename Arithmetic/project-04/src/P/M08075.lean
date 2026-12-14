module
public import P.M53531

@[expose] public section

noncomputable section

namespace w439130.w165611

open MvPolynomial

def w734258 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : w247009 F δ) (a : F) (x : Fin 2 → F), f.lift (a • x) = a ^ δ • f.lift x

def w562592 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : w247009 F δ) (x : Fin 2 → F), x ≠ 0 → f.lift x ≠ 0

def w933987 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : w247009 F δ) (a : F) (x : Fin 2 → F), a ≠ 0 →
    (f.w504043 (a • x) ↔ f.w504043 x)

def w676904 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : w247009 F δ) (x : Fin 2 → F), f.w504043 x → f.w504043 (f.lift x)

def w468787 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : w247009 F δ) (S : Set F) (B : ℕ),
    {t : F | f.w504043 ![t, 1]} ⊆ S → S.encard ≤ B → f.w153270 (B + 1)

end w439130.w165611
