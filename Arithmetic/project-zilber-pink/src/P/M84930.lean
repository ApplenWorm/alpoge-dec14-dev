import P.M42314
import P.M64320

set_option autoImplicit false
noncomputable section
namespace w399838.w922160
open w581521 w581521.w063846 MvPolynomial w891328
open w909238 (w915899 v644959 v601406 w141077 v111648 w122178)
open v568754 (w403676)

def w328365 (D : w063846) (Γ : Subgroup (w473129 D.n)) (w : ℕ) {m : ℕ} (η : w295602 D.n ℝ → Fin m → ℂ) : Prop := w561525.w670450 D η ∧
  (∀ i, (η · i) ∈ D.w414667 ∧ w403676 D Γ w (η · i)) ∧ ∀ φ ∈ D.w414667, w403676 D Γ w φ → ∃ c : Fin m → ℂ, ∀ y ∈ D.X, φ y = c ⬝ᵥ η y
def v033979 {n r' : ℕ} (L : w148367 n) (J : Fin n → ℝ) (Θ : Fin r' → w196953 L J → ℂ) (Λ : Subgroup (GL (Fin n) ℤ)) (M R : ℕ) : Prop :=
  ∃ (r : ℕ) (θ : Fin r → w196953 L J → ℂ) (ξ : ℂ) (𝒬 : Set (Fin r → MvPolynomial (Fin r') ℂ)), w620157 L J Θ Λ R ξ ∧ v827334 L J θ M R ξ ∧
    (∀ P ∈ 𝒬, ∀ i, v071449 R (P i) ∧ ∀ d, (P i).coeff d ∈ IntermediateField.adjoin ℚ {ξ}) ∧
      ∀ y ∈ v202846 L J, ∀ x ∈ v439092 L J Θ {y}, (∀ P ∈ 𝒬, v644959 P x = 0 ∨ v644959 P x ∈ v439092 L J θ {y}) ∧ ∃ P ∈ 𝒬, v644959 P x ≠ 0

def w574885 : Prop := ∀ (D : w063846) M w d, ∀ Γ ≤ D.w499190 M, 3 ∣ M → Γ.relIndex (D.w499190 M) ≠ 0 →
  (∀ n (f : _ → Fin n → ℂ), (∀ i, w926680.w380327 D Γ 1 w (f · i)) → w561525.w670450 D f → n ≤ d) →
  (∀ y ∈ D.X, ∃ f ∈ D.w414667, w403676 D Γ w f ∧ f y ≠ 0 ∧ ∀ β ∈ D.w499190 M, β ∉ Γ → f (v089970 β y) = 0) →
    ∃ m ≤ d, ∃ (u : _ → Fin (Γ.relIndex (D.w499190 M)) → Fin m → ℂ), ∃ o, w775528 D M w u Γ o ∧ w328365 D Γ w (u · o)
def w169621 : Prop := w671555 fun D M k r θ _ => ∀ j N m (u : _ → Fin N → Fin m → ℂ) Γ o b, w524132 b → D.n + r + j + N + m ≤ b → w317122 D M b →
  w671894 b (· ∈ w915899 D.X θ) → w775528 D M (k * j) u Γ o → w328365 D Γ (k * j) (u · o) → ∃ (Φ : _) (u' : _ → Fin N → Fin m → ℂ), ∃ o',
    v071449 (A 20 b) Φ ∧ w775528 D M (k * j) u' Γ o' ∧ w878349 Φ D u' θ j ∧ w328365 D Γ (k * j) (u' · o')
def w001283 : Prop := w671555 fun D M k _ _ _ => ∀ j N m (u : _ → Fin N → Fin m → ℂ) Γ o, 0 < j → w775528 D M (k * j) u Γ o → w328365 D Γ (k * j) (u · o) →
  ∀ c : v783488.w122178 D, AnalyticOnNhd ℂ (fun v => u (c.pt v) o) c.Ω ∧ w141077 c.Ω (fun v => u (c.pt v) o) ∧ v111648 c.Ω fun v => u (c.pt v) o
def w262555 : Prop := w671555 fun D M k _ θ 𝒯 => (∀ T ∈ 𝒯, T.card = 1) → ∀ Γ ≤ D.w499190 M, ∀ j m (η : _ → Fin m → ℂ) r' θ' s R ζ, 0 < j → s.factorial ∣ j →
  w524132 R → s + k * j ≤ R → w328365 D Γ (k * j) η → (∃ C : ℝ, ∀ y ∈ D.X, ‖η y‖ ≤ C * ‖θ y‖ ^ j) → w620157 D.L D.y₀ (r := r') θ' Γ s ζ →
    ∃ Θ l a, l ≤ R ∧ w122178 D η θ' Θ 1 l a ∧ v601406 D.X η (fun y => v644959 a (η y)) ∧ w671894 (A 9 R) (· ∈ w915899 D.X fun y => v644959 a (η y)) ∧
      v601406 D.X (fun y => w011396 𝒯 1 (θ y) Fin.elim0) Θ
def w467069 : Prop := w671555 fun D M k r θ 𝒯 => ∀ j N m (u : _ → Fin N → Fin m → ℂ) Γ o Φ b, w524132 b → r + j + m ≤ b → w671894 b (· ∈ w915899 D.X θ) →
  v071449 b Φ → w775528 D M (k * j) u Γ o → w878349 Φ D u θ j → w671894 (A 9 b) (w547025 D.X (u · o) fun y => w011396 𝒯 1 (θ y) Fin.elim0)
def w746364 : Prop := ∀ (D : w063846) (κ ι : Type) [Fintype κ] [Fintype ι] r η θ' Θ k l a (Z : _ → ι → ℂ) b, w122178 D (κ := κ) (r := r) η θ' Θ k l a →
  w524132 b → Fintype.card κ + Fintype.card ι + r + l ≤ b → (∀ m, v071449 b (a m)) → w671894 b (w547025 D.X η Z) → w671894 (A 9 b) (w547025 D.X Θ Z)
def w056619 : Prop := ∀ (B ι κ : Type) [Fintype ι] [Fintype κ] (X : Set B) (Z : B → ι → ℂ) (Θ : B → κ → ℂ) b, w524132 b →
  Fintype.card ι + Fintype.card κ ≤ b → w671894 b (w547025 X Θ Z) → v601406 X Z Θ → ∀ x ∈ w915899 X Θ, ∃ P : ι → MvPolynomial κ ℂ, (∀ i, v071449 (A 20 b) (P i)) ∧
    v644959 P x ≠ 0 ∧ ∀ y ∈ X, ∀ s : ℂ, s ≠ 0 → ∃ t : ℂ, v644959 P (s • Θ y) = t • Z y
def w199456 : Prop := ∀ b, w524132 b → ∃ ξ, (∀ z : ℂ, w123946 b z → z ∈ IntermediateField.adjoin ℚ {ξ}) ∧
  ∀ n (L : w148367 n) J r (θ : Fin r → w196953 L J → ℂ) Γ ζ, w620157 L J θ Γ b ζ → w620157 L J θ Γ (A 9 b) ξ
def w616915 : Prop := v783589 fun L J M s => ∀ Γ, v185394 L J Γ s → ∀ r (Θ : Fin r → w196953 L J → ℂ) ζ, w620157 L J Θ (Γ ⊓ w499190 L J M) s ζ →
  ∃ R < w927159 s, s ≤ R ∧ w524132 R ∧ v033979 L J Θ (Γ ⊓ w499190 L J M) M R
def w161625 : Prop := w435188 → w780759 → w672629 → w730581 → w574885 → w169621 → w001283 → w262555 → w467069 → w746364 → w056619 → w199456 → ∀ F, w290201 F → w561525.w866334 F → w616915
def w383877 : Prop := w602770 → w616915 → w057328 → w855390

end w399838.w922160
