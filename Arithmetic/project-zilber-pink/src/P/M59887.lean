import P.M58596
import P.M18852

set_option autoImplicit false
noncomputable section
namespace w581521.v405338
open Matrix MvPolynomial w581521.v568754
open w810138 (w478944)
open w810138.F (w357546 v827334)
open w581521.w964983 (w488775)

section
variable {A κ : Type} (X : Set A) (θ : A → κ → ℂ)
def v468098 (δ : ℕ) (V : Set A) : Prop :=
  ∃ T : Set (MvPolynomial κ ℂ), (∀ P ∈ T, P.IsHomogeneous δ) ∧ V = {x ∈ X | ∀ P ∈ T, eval (θ x) P = 0}
def w133511 (c : ℕ) (V : Set A) : Prop :=
  ∀ S : Finset A, ↑S ⊆ V → (∀ p ∈ S, ∀ q ∈ S, w478944 (θ p) (θ q) → p = q) → S.card ≤ c
end
def w811979 : Prop := ∀ (A A' B κ κ' : Type) [Fintype κ] [Fintype κ'] (X : Set A) (X' : Set A') (Y : Set B) (j : A → A' → B)
  (θ : A → κ → ℂ) (θ' : A' → κ' → ℂ) (η : B → κ × κ' → ℂ) 𝒯 w942810, v827334 X θ 𝒯 → v827334 X' θ' w942810 →
  (∀ z, ∃ x y, z = j x y) → (∀ x y, (j x y ∈ Y ↔ x ∈ X ∧ y ∈ X') ∧ ∀ p, η (j x y) p = θ x p.1 * θ' y p.2) →
  ∀ Z W, w810138.F.w989219 X (w357546 θ) Z → w810138.F.w989219 Y (w357546 η) W → (∀ x y, j x y ∈ W → x ∈ Z) →
    ∃ (m c : ℕ) (W' : Set B), w810138.F.v556251 Y (w357546 η) W' ∧ ¬ W ⊆ W' ∧ w810138.F.dim Y (w357546 η) W ≤ w810138.F.dim X (w357546 θ) Z + m ∧
      (∀ x y, j x y ∈ W \ W' → ∃ F, w810138.F.w989219 X' (w357546 θ') F ∧ y ∈ F ∧ (∀ t ∈ F, j x t ∈ W) ∧
        m ≤ w810138.F.dim X' (w357546 θ') F) ∧ (m = 0 → ∀ x, w133511 θ' c {y | j x y ∈ W \ W'})
def w713486 : Prop := w810138.F.v575289 → w810138.F.v952115 → w810138.F.w738794 → w811979
def w152561 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 w060384 sp w632472 ζ, v827334 X θ 𝒯 →
  w810138.F.Spec X θ w060384 sp w632472 ζ → (∀ δ, ∃ c, ∀ V, v468098 X θ δ V → w133511 θ c {p ∈ V | ¬ w810138.F.v383889 X θ sp V p}) →
    ∀ δ, ∃ c : ℕ, ∀ V, v468098 X θ δ V → {W | w810138.F.w061664 X (w357546 θ) w060384 V W}.encard ≤ c
def w461763 : Prop := w810138.F.w781405 → w810138.F.w410957 → w810138.F.w966260 → w810138.F.w738794 → w810138.F.w513889 → w810138.F.w260135 → w810138.F.w645496 → w810138.F.w881752 → w152561
def w696546 : Prop := ∀ (A G : Type) [Group G] (a : G → A → A) (Λ : Subgroup G) (X : Set A) (𝓕 𝓕' : Set (A → ℂ))
  (w060384 w203621 : Set A → Prop), v805736.w446365.v748001 a Λ X 𝓕 𝓕' → w810138.F.w937705 X 𝓕 → (∀ S, w060384 S → ∀ γ, w060384 (a γ '' S)) →
  (∀ S', w203621 S' ↔ ∃ S, w060384 S ∧ S' = w810138.F.v609327 a ⊤ S) → w810138.F.w755641 X 𝓕 w060384 →
    (∀ V, w810138.F.v556251 X 𝓕' V → {W | w810138.F.w061664 X 𝓕' w203621 V W}.encard ≤ {W | w810138.F.w061664 X 𝓕 w060384 V W}.encard) ∧
    ∀ c : ℕ, ∃ c' : ℕ, ∀ 𝒦 : Set (Set A), (∀ V ∈ 𝒦, w810138.F.v556251 X 𝓕 V ∧ (∀ γ, a γ '' V ∈ 𝒦) ∧ (∀ V' ∈ 𝒦, V ∩ V' ∈ 𝒦) ∧
      {W | w810138.F.w061664 X 𝓕' w203621 (w810138.F.v609327 a ⊤ V) W}.encard ≤ c) → ∀ V ∈ 𝒦, {W | w810138.F.w061664 X 𝓕 w060384 V W}.encard ≤ c'
def w781935 : Prop := w810138.F.w966260 → w696546
def w876214 : Prop := w911354 fun D M κ _ θ => ∀ Λ w, w049370 D M Λ → ∃ N : ℕ, ∀ (ι : Type) [Fintype ι] (u : ι → w295602 D.n ℝ → ℂ),
  (∀ i, u i ∈ D.w414667 ∧ w403676 D Λ w (u i)) → ∃ P : MvPolynomial ι (MvPolynomial κ ℂ), (∀ m, (P.coeff m).IsHomogeneous N) ∧
    ∀ a, ∀ y ∈ D.X, eval a (map (eval (θ y)) P) = 0 ↔ ∃ γ ∈ D.w499190 M, ∑ i, a i * u i (v089970 γ y) = 0
def w287713 : Prop := F.w249175 → w444342 → w181703 → w876214
def w262357 : Prop := ∀ D : w063846, ∃ B : w295602 D.n ℝ → w196953 D.L D.y₀, (∀ y ∈ D.X, w012146 D.L D.y₀ y (B y)) ∧
  (∀ y F, w012146 D.L D.y₀ y F → ∃ s : ℂ, s ≠ 0 ∧ ∀ Γ k f, w232148 D.L D.y₀ Γ k f → f F = s ^ k * f (B y)) ∧
  ∀ Γ ≤ D.w499190 1, ∀ k, (∀ f, w232148 D.L D.y₀ Γ k f → D.w750543 (f ∘ B) ∧ w403676 D Γ k (f ∘ B) ∧ w488775 D k (f ∘ B)) ∧
    ∀ u, D.w750543 u → w403676 D Γ k u → w488775 D k u → ∃ f, w232148 D.L D.y₀ Γ k f ∧ ∀ y ∈ D.X, f (B y) = u y
def w533422 : Prop := F.w249175 → w640954 → w444342 → w262357
structure w963519 (D : w063846) (Γ : Subgroup (w473129 D.n)) (k : ℕ) {ι : Type} (u : w295602 D.n ℝ → ι → ℂ) : Prop where
  w457948 : ∀ i, (fun y => u y i) ∈ D.w414667 ∧ w403676 D Γ k fun y => u y i
  ne : ∀ y ∈ D.X, u y ≠ 0
  sep : ∀ x ∈ D.X, ∀ y ∈ D.X, w478944 (u x) (u y) → y ∈ w059429 Γ {x}
def w447751 : Prop := w234091.w335149 fun D D' E e => ∃ c : ℕ, ∀ (G : w508236 E.n) (X : ℕ), w234091.w591806 G X →
  (∀ b, w234091.v780494 e 0 b ∈ G → w234091.v027078 D' b b = 0 → b = 0) → ∃ N : ℕ, 0 < N ∧ N ≤ (X + 2) ^ c ∧ ∀ (a : w295602 D.n ℤ) (b : w295602 D'.n ℚ),
    w234091.v780494 e (w684624 a) b ∈ G → (∀ z, w234091.v780494 e 0 z ∈ G → w234091.v027078 D' b z = 0) → ∃ t, (N : ℚ) • b = w684624 t

end w581521.v405338
