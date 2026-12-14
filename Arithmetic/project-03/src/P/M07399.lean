module
public import P.M05453
public import P.M27219
public import Mathlib.Computability.Partrec

@[expose] public section

noncomputable section

namespace w439130.w290523.w451509

open w351061 w439130.w165611 IsDedekindDomain NumberField Real Module Height

def w073688 : Prop :=
  ∀ E C : ℕ → ℕ → ℕ, w852305 E C → w011580 → w511057 → w826044 →
    w356963 50400 → w088377 9 → w630997 (w631452 E) (w139132 C)

def w969443 : Prop :=
  ∀ E C : ℕ → ℕ, w630997 E C →
    w766010 (fun m => E (2 * m + 1)) (fun m => 923521 * C (2 * m + 1) ^ 2)

def w928610 : Prop := ∀ E C : ℕ → ℕ, w630997 E C → w288323

def w523006 : Prop := ∀ E C : ℕ → ℕ, w766010 E C → w351871

def w194225 : Prop :=
  ∀ E C : ℕ → ℕ → ℕ → ℕ, Computable (fun p : ℕ × ℕ × ℕ => E p.1 p.2.1 p.2.2) →
    Computable (fun p : ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2) →
      Computable (w395700 E) ∧ Computable (w051666 C) ∧
        Computable (w413171 E) ∧ Computable (w194488 C)

end w439130.w290523.w451509
