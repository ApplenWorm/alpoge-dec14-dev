import P.M59887
import P.M06243
import P.M74762

set_option autoImplicit false
noncomputable section
namespace w581521.v405338
open w810138.F (w357546 v827334)

abbrev w478512 {A : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (Z W : Set A) : Prop := Maximal (fun Y => w810138.F.w989219 X 𝓕 Y ∧ Y ⊆ Z) W
def w969794 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 w060384 sp w632472 ζ, v827334 X θ 𝒯 →
  w810138.F.Spec X θ w060384 sp w632472 ζ → (∀ δ, ∃ c, ∀ V, v468098 X θ δ V → w133511 θ c {p ∈ V | ¬ w810138.F.v383889 X θ sp V p}) →
    ∀ δ, ∃ N, ∀ V, v468098 X θ δ V → ∀ W, w810138.F.w061664 X (w357546 θ) w060384 V W → ∃ Z, v468098 X θ N Z ∧ w478512 X (w357546 θ) Z W
def w544347 : Prop := w579524 → w969794
def w316151 : Prop := ∀ (A G : Type) [Group G] (a : G → A → A) (Λ : Subgroup G) (X : Set A) (𝓕 𝓕' : Set (A → ℂ))
  (w060384 w203621 : Set A → Prop), v805736.w446365.v748001 a Λ X 𝓕 𝓕' → w810138.F.w937705 X 𝓕 → (∀ S, w060384 S → ∀ γ, w060384 (a γ '' S)) →
  (∀ S', w203621 S' ↔ ∃ S, w060384 S ∧ S' = w810138.F.v609327 a ⊤ S) → w810138.F.w755641 X 𝓕 w060384 →
    (∀ V W, w810138.F.v556251 X 𝓕' V → w810138.F.w061664 X 𝓕' w203621 V W → ∃ Y, w810138.F.w061664 X 𝓕 w060384 V Y ∧ w810138.F.v609327 a ⊤ Y = W) ∧
    (∀ 𝒦 : Set (Set A), (∀ V ∈ 𝒦, w810138.F.v556251 X 𝓕 V ∧ (∀ γ, a γ '' V ∈ 𝒦) ∧ ∀ V' ∈ 𝒦, V ∩ V' ∈ 𝒦) → ∀ V ∈ 𝒦, ∀ W,
      w810138.F.w061664 X 𝓕 w060384 V W → ∃ V' ∈ 𝒦, w810138.F.w061664 X 𝓕' w203621 (w810138.F.v609327 a ⊤ V') (w810138.F.v609327 a ⊤ W)) ∧
    (∀ Z W, w810138.F.v556251 X 𝓕' Z → w810138.F.w989219 X 𝓕 W → w478512 X 𝓕' Z (w810138.F.v609327 a ⊤ W) → w478512 X 𝓕 Z W) ∧
    ∀ Z W, w810138.F.v556251 X 𝓕 Z → w478512 X 𝓕 Z W →
      ∃ s : Set (G ⧸ Λ), w478512 X 𝓕' (w810138.F.v609327 a ⊤ (Z ∩ ⋂ q ∈ s, a q.out '' Z)) (w810138.F.v609327 a ⊤ W)
def w804467 : Prop := w810138.F.w966260 → w316151
def w465120 : Prop := ∀ (D : w063846) Γ (κ : Type) [Fintype κ] (θ : w295602 D.n ℝ → κ → ℂ) 𝒯, v724242 D.L D.y₀ Γ → D.Base 3 θ 𝒯 →
  ∀ (N : ℕ) (ι : Type) [Finite ι] (γ : ι → Γ) (s : Set ι), ∃ C, ∀ Z, v468098 D.X θ N Z →
    w350593 D.L D.y₀ Γ C (w059429 Γ (Z ∩ ⋂ q ∈ s, v089970 (γ q).1 '' Z))
def w834971 : Prop := w579524 → w262357 → w465120

end w581521.v405338
