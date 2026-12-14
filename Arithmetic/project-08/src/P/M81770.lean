module
public import P.M63409
public import P.M49703

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module
open scoped MatrixGroups Classical

def w740068 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    w336002 ≤ p → 720 * finrank ℚ F < p → ¬ w763110 W p →
      w280357 (w420111 W) ≤ 2 / (p + 1) * ht (w420111 W) + log p ^ 2

def w754395 : Prop :=
  w293809 → w912795 → w634010 → w950417 → w878901 →
    w017667 → w308041 → w697638 → w339591 → w740068 →
      w212785

end w387988
