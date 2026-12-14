module

public import P.M10520

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.w502244

open w357961.w080701

abbrev Box {σ : Type} (q : σ → ℕ) : Type := ∀ α, ZMod (q α)

abbrev w561867 (Pl w776805 σ : Type) : Type := (Pl × Fin 2) ⊕ w776805 ≃ σ

namespace w561867

variable {Pl w776805 σ : Type} (e : w561867 Pl w776805 σ)

def up (π : Pl) : σ := e (Sum.inl (π, 0))

def lo (π : Pl) : σ := e (Sum.inl (π, 1))

def w417928 (α : σ) : Prop := ∃ π, e.lo π = α

def w907039 (α : σ) : Prop := ∃ π, e.up π = α

variable {q : σ → ℕ}

def w013313 (v : ℤ) (X : Box q) : Box q := fun α =>
  match e.symm α with
  | Sum.inl (π, i) =>
      if i = 0 then X α + (((v * ((X (e.lo π)).val : ℤ) : ℤ)) : ZMod (q α)) else X α
  | Sum.inr _ => X α

theorem w084380 (v : ℤ) (X : Box q) (π : Pl) :
    e.w013313 v X (e.up π) = X (e.up π) + (((v * ((X (e.lo π)).val : ℤ) : ℤ)) : ZMod (q (e.up π))) := by
  simp [w013313, up]

theorem w991793 (v : ℤ) (X : Box q) (π : Pl) : e.w013313 v X (e.lo π) = X (e.lo π) := by
  simp [w013313, lo]

theorem w746800 (v : ℤ) (X : Box q) (j : w776805) : e.w013313 v X (e (Sum.inr j)) = X (e (Sum.inr j)) := by
  simp [w013313]

theorem w922830 (v : ℤ) (X : Box q) : e.w013313 (-v) (e.w013313 v X) = X := by
  funext α
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π, i⟩ | j
  · fin_cases i
    · show e.w013313 (-v) (e.w013313 v X) (e.up π) = X (e.up π)
      rw [w084380, w084380, w991793]
      push_cast
      ring
    · show e.w013313 (-v) (e.w013313 v X) (e.lo π) = X (e.lo π)
      rw [w991793, w991793]
  · rw [w746800, w746800]

theorem w894044 (v : ℤ) (X : Box q) : e.w013313 v (e.w013313 (-v) X) = X := by
  have h := e.w922830 (-v) X
  rwa [neg_neg] at h

def w381272 (v : ℤ) : Box q ≃ Box q where
  toFun := e.w013313 v
  invFun := e.w013313 (-v)
  left_inv := e.w922830 v
  right_inv := e.w894044 v

theorem w034583 (v : ℤ) (X : Box q) (α : σ) (hα : ¬ e.w907039 α) : e.w381272 v X α = X α := by
  show e.w013313 v X α = X α
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π, i⟩ | j
  · fin_cases i
    · exact absurd ⟨π, rfl⟩ hα
    · exact e.w991793 v X π
  · exact e.w746800 v X j

theorem w449472 (v : ℤ) (X : Box q) (π : Pl) :
    e.w381272 v X (e.up π) = X (e.up π) + (((v * ((X (e.lo π)).val : ℤ) : ℤ)) : ZMod (q (e.up π))) :=
  e.w084380 v X π

theorem w259327 [Fintype σ] [DecidableEq σ] [∀ α, NeZero (q α)] (v : ℤ) :
    v527728 (e.w381272 (q := q) v) :=
  w546029 _

end w561867

end w920300.w502244
