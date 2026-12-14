module
public import P.M26888
public import P.M42020
public import P.M93583
public import P.M91243
public import P.M98476
public import P.M19182

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w323032
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {ν : Type} [Fintype ν] [DecidableEq ν]

abbrev w130799 (x y : ν) : Type := {γ : ν // γ ≠ x ∧ γ ≠ y}

def w585325 (x y : ν) (hxy : x ≠ y) : Option (w130799 x y ⊕ Unit) ≃ ν where
  toFun := fun i => i.elim x (Sum.elim Subtype.val fun _ => y)
  invFun := fun γ => if h : γ = x then none else if h' : γ = y then some (.inr ()) else some (.inl ⟨γ, h, h'⟩)
  left_inv := by
    rintro (_ | (⟨γ, h, h'⟩ | ⟨⟩))
    · simp
    · simp [h, h']
    · simp [hxy.symm]
  right_inv := by
    intro γ
    by_cases h : γ = x
    · simp [h]
    · by_cases h' : γ = y
      · subst h'; simp [hxy.symm]
      · simp [h, h']

abbrev w510497 (w340002 : ν → ℕ) (x y : ν) : w130799 x y ⊕ Unit → ℕ := Sum.elim (fun γ => w340002 γ.1) fun _ => w340002 y

instance w417962 (w340002 : ν → ℕ) [∀ γ, NeZero (w340002 γ)] (x y : ν) : ∀ i, NeZero (w510497 w340002 x y i)
  | .inl γ => inferInstanceAs (NeZero (w340002 γ.1))
  | .inr _ => inferInstanceAs (NeZero (w340002 y))

abbrev w378841 (w : w178017 L) (w340002 : ν → ℕ) (x y : ν) : Type := ∀ γ : w130799 x y, w778835 w.D (w340002 γ.1)

variable {w : w178017 L} {sc : w816080} {g : w566519} {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)]

def w750388 {c : ℕ} (x y : ν) (hxy : x ≠ y) (X : ∀ γ, w131897 → w778835 w.D (w340002 γ)) (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (τ : L ≃ₐ[ℚ] L) (w056814 : ℝ)
    (w696289 : w646399 w sc g c (w130799 x y) Unit (w378841 w w340002 x y) (w778835 w.D (w340002 y)) (w340002 x) (w510497 w340002 x y)) :
    Prop :=
  w696289.τ = τ ∧ w696289.w056814 = w056814 ∧ w696289.X = X x ∧ (w696289.T₀ = fun o (γ : w130799 x y) => X γ.1 o) ∧ w696289.T₁ = X y ∧
    w696289.U (.inr ()) = X y ∧ (∀ γ, w696289.U (.inl γ) = X γ.1) ∧ ∀ i, w696289.a i = a (w585325 x y hxy i.1, i.2)

end w883580.Field.v690086.w993584.w323032
