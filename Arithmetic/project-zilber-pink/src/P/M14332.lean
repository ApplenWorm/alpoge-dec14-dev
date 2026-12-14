import Mathlib

set_option autoImplicit false
noncomputable section
namespace v805736.w693728

section
variable {A : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (w060384 : Set A → Prop)

def v556251 (W : Set A) : Prop := ∃ T ⊆ 𝓕, W = {p ∈ X | ∀ f ∈ T, f p = 0}
def w989219 (W : Set A) : Prop :=
  v556251 X 𝓕 W ∧ W.Nonempty ∧ ∀ Y Z, v556251 X 𝓕 Y → v556251 X 𝓕 Z → W ⊆ Y ∪ Z → W ⊆ Y ∨ W ⊆ Z
def v043199 (W : Set A) : Set ℕ :=
  {n | ∃ c : Fin (n + 1) → Set A, StrictMono c ∧ ∀ i, w989219 X 𝓕 (c i) ∧ c i ⊆ W}
def dim (W : Set A) : ℕ := sSup (v043199 X 𝓕 W)
def w316019 (W : Set A) : ℤ := (sInf {n | ∃ S, w060384 S ∧ W ⊆ S ∧ dim X 𝓕 S = n} : ℕ) - (dim X 𝓕 W : ℤ)
def w061664 (V W : Set A) : Prop := w989219 X 𝓕 W ∧ W ⊆ V ∧
  ∀ W', w989219 X 𝓕 W' → W ⊂ W' → W' ⊆ V → w316019 X 𝓕 w060384 W < w316019 X 𝓕 w060384 W'
def w018698 (S V W : Set A) : Prop :=
  ∃ T, w060384 T ∧ T ⊆ S ∧ Maximal (fun Y => w989219 X 𝓕 Y ∧ Y ⊆ V ∩ T) W ∧
    dim X 𝓕 V + dim X 𝓕 T < dim X 𝓕 W + dim X 𝓕 S
def w485932 : Prop := ∀ V, w989219 X 𝓕 V → {W | w061664 X 𝓕 w060384 V W}.Finite
def w912452 : Prop :=
  ∀ S V, w060384 S → w989219 X 𝓕 V → V ⊆ S → ∃ 𝒬 : Set (Set A), 𝒬.Finite ∧
    (∀ Q ∈ 𝒬, w018698 X 𝓕 w060384 S V Q) ∧ ∀ W, w018698 X 𝓕 w060384 S V W → ∃ Q ∈ 𝒬, W ⊆ Q
def v954721 (R : A → A → Prop) (D : Set A) : Set A := {q | ∃ p ∈ D, R p q}
def w924622 (R : A → A → Prop) (N : ℕ) : Prop :=
  ((∀ p ∈ X, w989219 X 𝓕 (v954721 R {p})) ∧ (∀ W, v556251 X 𝓕 W → v954721 R W = W) ∧
    (∀ S, w060384 S → w989219 X 𝓕 S) ∧ IsGreatest (v043199 X 𝓕 X) N ∧
    ∀ W, w989219 X 𝓕 W → ∃ S, IsLeast {S | w060384 S ∧ W ⊆ S} S) ∧
  w485932 X 𝓕 w060384 ∧ w912452 X 𝓕 w060384
end

end v805736.w693728
