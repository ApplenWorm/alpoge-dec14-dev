module

public import P.M34466
public import P.M57399

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w167928.w817360

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

variable {w : w883580.w178017} {σ : Type} [Fintype σ] [DecidableEq σ]

def w991289 (A B : σ → ℕ) : Box (Sum.elim A B) ≃ Box (Sum.elim B A) where
  toFun X := fun
    | .inl i => X (.inr i)
    | .inr i => X (.inl i)
  invFun Y := fun
    | .inl i => Y (.inr i)
    | .inr i => Y (.inl i)
  left_inv X := by funext s; cases s <;> rfl
  right_inv Y := by funext s; cases s <;> rfl

def w449164 (A B : σ → ℕ) [∀ s, NeZero (Sum.elim A B s)] [∀ s, NeZero (Sum.elim B A s)]
    (y : w889322 w (Box (Sum.elim A B))) : w889322 w (Box (Sum.elim B A)) :=
  v663963 (w991289 B A) (v477383.w546029 (w991289 B A)) y

end w920300.v468098.w167928.w817360
