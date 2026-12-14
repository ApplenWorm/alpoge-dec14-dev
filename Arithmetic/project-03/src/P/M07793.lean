module
public import P.M53531
public import P.M08075

@[expose] public section

noncomputable section

namespace w439130.w165611

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def w880496 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f g h : w247009 F δ) (M N : GL (Fin 2) F), f.v089376 g M → g.v089376 h N → f.v089376 h (N * M)

def w232638 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f g : w247009 F δ) (M : GL (Fin 2) F), f.v089376 g M →
    ∀ x, g.w504043 ((M : Matrix (Fin 2) (Fin 2) F).mulVec x) ↔ f.w504043 x

def w666377 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f g : w247009 F δ) (M : GL (Fin 2) F) (B : ℕ), f.v089376 g M → (g.w153270 B ↔ f.w153270 B)

def w002293 : Prop := w232638 → w933987 → w666377

def w342719 : Prop := ∀ (F : Type) [Field F] (δ : ℕ) (f : w247009 F δ) (M : GL (Fin 2) F), ∃ g : w247009 F δ, f.v089376 g M

def w662845 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : w247009 F δ) (a b c : Fin 2 → F), f.w504043 a → f.w504043 b →
    f.w504043 c → v095923 a b ≠ 0 → v095923 a c ≠ 0 → v095923 b c ≠ 0 →
      ∃ (g : w247009 F δ) (M : GL (Fin 2) F), f.v089376 g M ∧ g.w461013

def w419956 : Prop := w342719 → w232638 → w933987 → w662845

end w439130.w165611
