module
public import P.M55102
public import P.M26041

@[expose] public section

namespace w387988

open w351061 Real

def w383643 (c : ℕ) (P S : ℕ → ℕ) (n : ℕ) : ℕ :=
  80 * c ^ 2 * (72 * (n + 1) ^ 2) * P (3 * n + 2) * (S n + 1)

def w678670 (K : ℕ → ℕ) : ℕ → ℕ := w383643 w667882 w796319 (w746527 K)

def w044818 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, w481361 (1 / ((n : ℝ) + 1)) (K n)) → w349068 (w678670 K)

def w268747 : Prop :=
  ∀ (c : ℕ) (P S : ℕ → ℕ), w224247 → w679609 → w665571 → w647721 c →
    w712928 → w934460 P → w735541 → w846558 S →
      w349068 (w383643 c P S)

def w520726 : Prop :=
  Computable w124985 ∧ Computable w796319 ∧ Computable w361741 ∧
    ∀ K : ℕ → ℕ, Computable K → Computable (w678670 K)

end w387988
