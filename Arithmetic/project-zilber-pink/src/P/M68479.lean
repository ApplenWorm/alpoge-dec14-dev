import P.M10465
import P.M24247

set_option autoImplicit false
noncomputable section
namespace w581521.H
open Matrix Complex MvPolynomial w581521.w063846
abbrev w430135 {n : ℕ} (γ : w427199 n ℤ) : w427199 n ℚ := γ.map Int.cast

def w750996 : Prop := w911354 fun D M _ _ θ => (∀ x ∈ D.X, ∀ P : MvPolynomial (Fin D.n) ℂ,
    (∀ γ ∈ D.w499190 M, eval (D.co D.y₀ (v089970 γ x)) P = 0) → ∀ y ∈ D.X, eval (D.co D.y₀ y) P = 0) ∧
  ∀ W, w810138.F.w989219 D.X (w810138.F.w357546 θ) W → ∃ (B : Set (w295602 D.n ℝ)) (h : w295602 D.n ℝ → ℂ) (U : w508236 D.n), B ⊆ W ∧ h ∈ w810138.F.w357546 θ ∧
    (∃ y ∈ W, h y ≠ 0) ∧ (∀ y ∈ W, h y ≠ 0 → y ∈ w059429 (D.w499190 M) B) ∧
    (∀ f f', D.w750543 f → D.w750543 f' → (∀ y ∈ B, f y * f' y = 0) → (∀ y ∈ B, f y = 0) ∨ ∀ y ∈ B, f' y = 0) ∧
    ∀ y ∈ B, D.v970510 U y ∧ B ⊆ D.v460018 U y ∧ (∀ f, D.w750543 f → (∀ᶠ x in nhdsWithin y B, f x = 0) → ∀ x ∈ B, f x = 0) ∧
      ∀ P : MvPolynomial (Fin D.n) ℂ, (∀ x ∈ B, eval (D.co D.y₀ x) P = 0) → ∀ x ∈ D.v460018 U y, eval (D.co D.y₀ x) P = 0
def w538605 : Prop := ∀ (D : w063846) (c : D.w498032), ∃ π : Fin 5 → w427199 D.n ℚ, (∀ j, π 4 *ᵥ w684624 (c.N j) = w684624 (c.N j)) ∧
  (∀ a b, π a * π b = if a = b then π a else 0) ∧ ∑ a, π a = 1 ∧
  ∀ s : ℚ, 0 < s → D.v463352 D (∑ a : Fin 5, s ^ (2 - (a.val : ℤ)) • π a)
def w406817 : Prop := ∀ (D : w063846) (κ : Type) [Fintype κ] (θ : w295602 D.n ℝ → κ → ℂ) 𝒯, D.Base 3 θ 𝒯 → ∀ c : D.w498032,
  ∃ C : ℝ, ∀ y ∈ c.set, Real.exp (-(C * (1 + ‖y‖))) ≤ w987572 D θ 𝒯 y
def w812281 : Prop := w538605 → w406817 → w355539

variable {D : w063846} (C : D.v410370)
structure w925012 (k j l q Y : ℕ) (ζ : ℂ) (𝒜 : Set (w427199 D.n ℚ)) {m : ℕ} (b : Fin m → w427199 D.n ℚ → w295602 D.n ℝ → ℂ) : Prop where
  den : ∀ α ∈ 𝒜, w802580 D q α ∧ w802580 D q α⁻¹ ∧ ∀ a, D.w387038 (3 * q ^ 2) (k * j) (b a α)
  w754151 : ∀ α ∈ 𝒜, ∀ γ ∈ D.w499190 3, α * w430135 γ.1 ∈ 𝒜 ∧ w430135 γ.1 * α ∈ 𝒜 ∧ ∀ a, ∀ x ∈ D.X, b a (w430135 γ.1 * α) x = b a α x ∧
    b a α (v089970 γ x) = D.w825404 (γ.1.map Int.cast) x ^ (k * j) * b a (α * w430135 γ.1) x
  w670872 : ∀ σ x x' u, σ ζ = ζ → C.w180751 σ x x' u → ∀ α ∈ 𝒜, ∃ β ∈ 𝒜, (∃ x'' u'', C.w180751 σ (v481252 D α x) x'' u'' ∧ w502244 u u'' α β) ∧
    ∀ a i, σ (b a α x / C.θ 3 x i ^ j) = b a β x' / C.θ 3 x' i ^ j
  small : ∀ a, ∃ p : Polynomial (MvPolynomial (Fin (C.r 3)) ℤ), p.Monic ∧ p.natDegree ≤ Y ∧
    (∀ e, (p.coeff e).IsHomogeneous (j * (p.natDegree - e)) ∧ ∀ ν, |(p.coeff e).coeff ν| ≤ 2 ^ Y) ∧
    ∀ α ∈ 𝒜, ∀ x ∈ D.X, p.eval₂ (aeval (C.θ 3 x)).toRingHom (b a α x) = 0
  sep : ∀ U, D.v970510 U D.y₀ → ∀ α ∈ 𝒜, ∀ β ∈ 𝒜, ∀ x ∈ D.X, (∀ a, b a α x = b a β x) →
    ∃ δ ∈ D.w499190 3, ∀ v ∈ U, β *ᵥ v = (w430135 δ.1 * α) *ᵥ v
  core : ∀ U, D.v970510 U D.y₀ → ∀ w : w427199 D.n ℤ, IsCoprime w.det q →
    (∀ x, w217210 (q ^ 2) (w * ad D.L ℤ x) (ad D.L ℤ (w *ᵥ x) * w)) →
    (∀ α ∈ 𝒜, ∀ v, w684624 v ∈ U.map α.mulVecLin → ∃ v', (α * w430135 w * α⁻¹) *ᵥ w684624 v = w684624 v') →
      D.v460018 U D.y₀ = D.X → ∀ v, w684624 v ∈ U → ∀ i, (l : ℤ) ∣ (w *ᵥ v - v) i
def w169621 (S : w911996) : Prop := ∀ D : w063846, ∃ (c k j m : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧ (∀ i, D.w387038 3 k fun y => (S.C D).θ 3 y i) ∧
  ∀ (Z : ℕ) (N : ℤ), 2 ≤ Z → N ≠ 0 → |N| ≤ 2 ^ Z → ∃ (l q : ℕ) (𝒜 : Set (w427199 D.n ℚ)) (b : Fin m → _), l.Prime ∧ Z ≤ l ∧
    ¬ (l : ℤ) ∣ N ∧ l ∣ q ∧ 0 < q ∧ q ≤ Z ^ c ∧ w925012 (S.C D) k j l q (Z ^ c) ζ 𝒜 b
def w543154 : Prop := w365847 → w750996 → w888092 → N.w013658 → N.w826153 → ∀ S, w169621 S
def w015875 : Prop := w883958 → w149537 → w365847 → w750996 → w355539 → ∀ S, w621237 S
def w120914 : Prop := w883958 → w149537 → w112019 → w288750 → v286093 → w365847 → w573373 → w700457 → w406817 → N.w255217 → N.w632331 → N.w314115 →
  ∀ S, w169621 S → v116446 S → w460792 S
end w581521.H
