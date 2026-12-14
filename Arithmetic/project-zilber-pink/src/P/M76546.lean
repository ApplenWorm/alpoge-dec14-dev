import P.M23661
import P.M89191
import P.M39514

set_option autoImplicit false
noncomputable section
namespace w399838.w881619
open w581521 w581521.w063846 MvPolynomial w909238
open w810138 (w478944)
open w299695 (w981314)

section
variable (D : w063846) {r : ℕ} (θ' : Fin r → w196953 D.L D.y₀ → ℂ)
def w397177 (K : Set ℂ) (U : Set (w295602 D.n ℝ)) : Prop := ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ K, σ z = z) → ∀ y ∈ U, ∃ y' ∈ U,
  (σ ∘ ·) '' v439092 D.L D.y₀ θ' {y} = v439092 D.L D.y₀ θ' {y'}
def w307985 (M : ℕ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop := ∀ Λ, D.w499190 M ≤ Λ → Λ ≤ D.w499190 1 → ∀ U (w d e : ℕ) (K : IntermediateField ℚ ℂ),
  0 < e → v715206 d K → v468098 D.L D.y₀ Λ w U → w397177 D θ' K U → w133511 D.L D.y₀ Λ θ' K (C w e * (d : ℝ) ^ (1 / (e : ℝ))) ((C w 1 * d : ℝ) ^ κ) U
end
def w164138 : Prop := ∀ (B κ : Type) (X : Set B) (θ : B → κ → ℂ) (K : Subfield ℂ) δ V, Countable K → w981314 X θ Set.univ δ V →
  (∀ σ : ℂ ≃+* ℂ, (∀ z ∈ K, σ z = z) → ∀ y ∈ V, ∃ y' ∈ V, w478944 (σ ∘ θ y) (θ y')) → w981314 X θ K δ V
def w033972 : Prop := w911354 fun D M κ _ θ => ∀ r θ' Θ k l a (ξ : ℂ) b C w568087, w122178 D (r := r) θ θ' Θ k l a → 16 ≤ b → Fintype.card κ ≤ b → r ≤ b →
  k ≤ b → w123946 b ξ → (∀ m i, (a m).coeff i ∈ IntermediateField.adjoin ℚ {ξ}) →
  (∀ σ : ℂ ≃+* ℂ, σ ξ = ξ → ∀ y ∈ D.X, ∃ y' ∈ D.X, w478944 (σ ∘ θ y) (θ y')) → w028134 D M θ ξ C w568087 →
    w307985 D θ' M (fun w e => w731930 3 b * (C w (b * e) + C w 1 + 1) ^ b) w568087
def w089537 : Prop := ∀ (D : w063846) M s r θ' ζ b₀ b C C' κ, 0 < M → 3 ∣ M → v827334 D.L D.y₀ (r := r) θ' M s ζ → w317122 D 1 b₀ →
  (s * M ^ D.n ^ 2).factorial + 2 ^ s * s + (D.n * b₀ + D.n + 1) ^ (s + 1) ≤ b → 0 < κ → w307985 D θ' M C κ →
  (∀ δ e, b ^ 2 * C (b ^ 3 * δ) e ≤ C' δ e) → w222283 D.L D.y₀ θ' M s ζ C' κ
def w098132 : Prop := ∀ (D : w063846) (κ : Type) [Fintype κ] r θ θ' Θ k l a b S, w122178 D (κ := κ) (r := r) θ θ' Θ k l a → w524132 b → Fintype.card κ ≤ b →
  r ≤ b → l ≤ b → (∀ m, v071449 b (a m)) → w671894 b (· ∈ w915899 D.X θ) → Q.w290879 b D.X θ S → w838303 D.L D.y₀ θ' (A 60 b) S
def w720146 : Prop := ∀ (D : w063846) M Γ, 0 < M → v724242 D.L D.y₀ Γ → ∀ S V W, w061664 D.L D.y₀ Γ V W →
  IsLeast {S | w733592 D.L D.y₀ Γ S ∧ W ⊆ S} S → v005280 D.L D.y₀ Γ W (V ∩ w059429 (D.w499190 M) S)
def w397094 : Prop := ∀ n (L : w148367 n), ∀ J ∈ w715738 L, ∀ J' ∈ v202846 L J, ∀ M R r (θ : Fin r → w196953 L J → ℂ) ζ, v827334 L J θ M R ζ →
  ∃ θ' : Fin r → w196953 L J' → ℂ, v827334 L J' θ' M R ζ ∧ ∀ C k c, w222283 L J' θ' M R ζ C k ∧ w073293 L J' θ' M c →
    w222283 L J θ M R ζ C k ∧ w073293 L J θ M c
def w424917 : Prop := F.w007567 → w441581 → w763814 → w933428 → w397094 → w033972 → w089537 → w098132 → w720146 → ∀ F, w290201 F → w883958 F → Q.w588512 F → w057328

end w399838.w881619
