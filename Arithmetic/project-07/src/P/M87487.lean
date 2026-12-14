module
public import P.M53531
public import P.M08075
public import P.M07793
public import P.M31937

@[expose] public section

noncomputable section

namespace w439130.w165611

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def w037881 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (δ : ℕ) (X : ℝ), {s : ℝ | s ≤ X ∧ ∃ g : w247009 F δ, g.size = s}.Finite

def w694467 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (δ : ℕ) (f : w247009 F δ), ¬ f.w153270 2 →
    ∃ (g : w247009 F δ) (M : GL (Fin 2) F), f.v089376 g M ∧ w693223 g

def w628264 : Prop := w037881 → w662845 → w880496 → w694467

def w594238 : Prop := w666377 → w694467 → w579220

end w439130.w165611
