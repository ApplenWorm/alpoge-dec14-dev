import P.M53575

set_option autoImplicit false
noncomputable section
namespace w581521.E7
open Matrix Complex NumberField w581521.w209888
open w692049 (w793557 w277309)
open E (w870640 w265173 v734540)
open w581521.Lie (v298013 w059037)

def w835103 : Prop := ∀ (D : w063846) (l M : ℕ), l.Prime → 3 ≤ M → M.Coprime l → ∀ α ∈ w265173 D l M, ∀ ω ∈ W.w137743 D, α * ω = ω * α
def w638533 : Prop := ∀ (F : Type) [Field F] [NumberField F] (m : ℕ) (ω : F →+* w427199 m ℚ) (l : ℕ) [Fact l.Prime] (ε : w427199 m ℚ_[l]),
  (∀ b : 𝓞 F, ∃ A, ω b = w277309 A) → ε ∈ Submodule.span ℚ_[l] (v734540 '' Set.range ω) → ε * ε = ε → w732326 1 ε
def w631695 : Prop := ∀ n (L : w148367 n) (l : ℕ) [Fact l.Prime] (h Z : w295602 n ℚ_[l]) (𝔰 : w579530 n ℚ_[l]) (T lam : w427199 n ℚ_[l]) (e : ℕ), 0 < e →
  v817048 L h = ⊤ → (∀ i, ∀ v ∈ wt L h i, lam *ᵥ v = ((l : ℚ_[l]) ^ e) ^ i • v) → v298013 L T → (∀ a ∈ insert h (𝔰 : Set _), T *ᵥ a = a) →
  Z ∈ 𝔰 → IsNilpotent (ad L ℚ_[l] Z) → ∃ C : ℝ, ∀ ϑ, w490593 L ϑ → (∀ g ∈ ({ϑ, ϑ⁻¹} : Set _), g ∈ Algebra.adjoin ℚ_[l]
    (ad L ℚ_[l] '' ↑(wt L h 0 ⊓ w831843 L 𝔰 ⊔ ⨆ i > 0, wt L h i))) → ∀ (B : ℕ) (s : ℚ_[l]), ‖s‖ ≤ l ^ B →
    let g := IsNilpotent.exp (s • ad L ℚ_[l] Z) * lam ^ (2 * n * B) * ϑ
    w732326 C (g * T * g⁻¹)
def w077090 : Prop := w046856 fun {n} L K _ I => ∃ h ∈ I, v817048 L h = ⊤ ∧ ∃ s : Finset (w295602 n K), (∀ a ∈ s, a ∈ I ∧ v817048 L a = ⊤ ∧
  ∀ b, w059037 L K h b = 0 → w059037 L K a b = 0) ∧ ∀ b ∈ I, w059037 L K h b = 0 → b ∈ Submodule.span K (s : Set _)
def w128163 : Prop := w046856 fun {n} L K _ I => ∀ (A : w427199 n K), ∀ x ∈ I, (minpoly K A).Separable → ad L K x ∈ Algebra.adjoin K {A} →
  ¬ I ≤ v817048 L x → ∃ T ∈ Algebra.adjoin K {ad L K x}, v298013 L T ∧ IsOfFinOrder T ∧ (∀ v ∈ v817048 L x, T *ᵥ v = v) ∧
    ∀ 𝔫, Lie.Sub L 𝔫 → (∀ v, T *ᵥ v - v ∈ 𝔫) → I ≤ 𝔫
def w868753 : Prop := ∀ (l : ℕ) [Fact l.Prime] (s : Finset (w564480 l)), (∀ τ : w564480 l ≃+* ℂ, ∀ c ∈ s, star (τ c) = τ c) →
  ∃ (L : w870640) (_ : NumberField L) (_ : IsTotallyReal L) (_ : IsGalois ℚ L) (j : L →+* w564480 l), ↑s ⊆ Set.range j
def w310641 : Prop := ∀ n (L : w148367 n), ∀ x ∈ w715738 L, ∀ s : w427199 n ℂ, sᵀ * w825663 L ℂ * s = w825663 L ℂ → Commute s (ad L ℂ (v337716 x)) →
  Commute s (s.map star) → IsOfFinOrder s → s.map star = s
def w869592 : Prop := ∀ (L : w870640) (σ : ℂ ≃+* ℂ) (r : ℕ), FiniteDimensional ℚ L → 0 < r →
  ∃ (p : ℕ) (v : w793557 p), w293723.w686899 v ∧ ¬ p ∣ r ∧ ∀ a ∈ L, v.σ a = σ a
def w874285 : Prop := E.w722121 → w293723.w435401 → w869592
def w551677 : Prop := ∀ (D : w063846) (C : D.v410370) k y (M : ℕ), C.w231743 k y → 0 < M → ∃ k' : w870640, k ≤ k' ∧ C.w231743 k' y ∧
  ∀ u, E.v419327 C k' y u → w217210 M (u M) 1
def w775030 : Prop := ∀ (D : w063846) U y, D.w496948 U y → E.w202300 D U → ∃ V x 𝔱, D.w668408 V y ∧ (∀ a ∈ V, ∀ b ∈ U, ad D.L ℚ a *ᵥ b ∈ U) ∧
  x ∈ D.v460018 V y ∧ D.w668408 𝔱 x ∧ D.w481399 𝔱 = 𝔱 ∧ 𝔱 ≤ V
end w581521.E7
