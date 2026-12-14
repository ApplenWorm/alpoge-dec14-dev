import P.M59750
import P.M43400
set_option autoImplicit false

namespace w406393
open E291425

def v084879 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (d : ι → ℕ) (f : ∀ i, w201436 1 (d i))
  (x : ι → Fin 2 → w687479) (W : Set (MvPolynomial (ι × Fin 2) w687479)), (∀ i, 2 ≤ d i) → (∀ i, x i ≠ 0) →
  (∀ A ∈ W, ∀ i, ∃ m : ℕ, A.IsWeightedHomogeneous (fun p => if p.1 = i then 1 else 0) m) →
  w744256.w826602 {n : ι → ℕ | ∀ A ∈ W, MvPolynomial.eval (fun p => (f p.1).v718188 (x p.1) (n p.1) p.2) A = 0}

end w406393
