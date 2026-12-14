module
public import P.M52356

@[expose] public section

noncomputable section

namespace w387988.w623502

def w541807 (B : ℕ) : Prop :=
  ∀ S T : Set ℂ, w209991 S → T ⊆ S → B < T.encard →
    EuclideanGeometry.Cospherical T →
      ∃ T' ⊆ S, (S \ T').encard ≤ 3 ∧ EuclideanGeometry.Cospherical T'

def w094364 : Prop := ∀ B : ℕ, w248332 B → w541807 (B + 7)

def w707277 (N : ℕ) : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), w377823 S → N < S.encard →
    ∃ T ⊆ S, (Collinear ℝ T ∧ (S \ T).encard ≤ 4) ∨
      (EuclideanGeometry.Cospherical T ∧ (S \ T).encard ≤ 3)

def w344608 : Prop :=
  ∀ N B : ℕ, w911438 N → w541807 B → w707277 (N + B + 4)

end w387988.w623502
