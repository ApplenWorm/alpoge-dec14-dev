module
public import P.M34589

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.w279396
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}

def w712334 {ι κ : Type} (w : ℝ) (r : w300491 p κ (w007973 K n ι)) : Submodule K (w007973 K n ι) :=
  (w548977 p (fun _ : κ => n) K 1 w).map (ev K (fun _ : κ => n) r).toLinearMap

variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

def w649324 : WittVector p (w007973 K n (α ⊕ β)) := w092630 p K (fun a => w317477 p _ K (.inl a)) den

def v805014 : w300491 p (α ⊕ β) (w007973 K n (α ⊕ β)) :=
  Sum.elim 0 fun l => rel p K n den num l * -w588920 n (w649324 p K n den)

def v209279 [Finite α] [Finite β] (t : ℕ) : w007973 K n (α ⊕ β) →ₗ[K] w007973 K n (α ⊕ β) :=
  ∑ I ∈ w861882 p (fun _ : α ⊕ β => n) t,
    LinearMap.mulRight K ((w649324 p K n den).coeff 0 ^ (n * (p ^ (n - 1) * t - w724118 p I)) *
      ev K _ (v805014 p K n den num) (monomial I 1)) ∘ₗ D p K I

end

end w439130.w966260.w279396
