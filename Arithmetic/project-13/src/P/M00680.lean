import P.M65388
import P.M74411

section

noncomputable section
namespace w439130.V.v878938
open w313156 w351061 NumberField Height MvPolynomial Module

structure System : Type 1 where
  σ : Type
  ν : Type
  B : Type
  [w285934 : Fintype σ]
  [w451581 : DecidableEq σ]
  [w299964 : Fintype ν]
  [w811347 : DecidableEq ν]
  [w487938 : Fintype B]
  [w762532 : DecidableEq B]
  β : σ ⊕ ν → B
  ρ : ν → MvPolynomial (σ ⊕ ν) ℤ
  homogeneous : ∀ i, ∃ k : B → ℕ, (ρ i).IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k

attribute [instance] System.w285934 System.w451581 System.w299964 System.w811347 System.w487938
    System.w762532

namespace System
variable (S : System)

abbrev v810589 (lead : S.B → S.σ) : Type := {s : S.σ // lead (S.β (.inl s)) ≠ s}

structure v827334 (lead : S.B → S.σ) : Type 1 where
  P : Pair
  X : S.σ ⊕ S.ν → P.K
  zero : ∀ i, aeval X (S.ρ i) = 0
  jacobian : (Matrix.of fun i j => aeval X (pderiv (.inr j) (S.ρ i))).det ≠ 0
  w867146 : ∀ s, X (.inl (lead (S.β (.inl s)))) = 1
  w734224 : ∀ b, P.x b = 1 ∨ ∃ l, P.x b = X l
  coord : ∀ l, X l = 0 ∨ ∃ b, P.x b = X l
  free : Fin P.n ≃ S.v810589 lead
  dual : ∀ j s, P.w107538 j (X (.inl s)) = if (free j).1 = s then 1 else 0

def v827334.gen {S : System} {lead : S.B → S.σ} (M : S.v827334 lead) (l : S.σ ⊕ S.ν) :
    Algebra.adjoin ℚ (Set.range M.X) :=
  ⟨M.X l, Algebra.subset_adjoin (Set.mem_range_self l)⟩

end System

open System

end w439130.V.v878938
