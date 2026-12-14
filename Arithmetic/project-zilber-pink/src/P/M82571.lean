import P.M31581
import P.M15439

set_option autoImplicit false
noncomputable section
namespace w399838.w424436
open w581521 Matrix
open w581521.Top (w559729)
open w581521.LT.M (w032377)
def w061410 : Prop := ∀ R (E : w559729) (K : w032377 E) (ι : Type) [Fintype ι] [DecidableEq ι], w524132 R → w734571 R K.a → w734571 R K.b →
  ∃ (β : Matrix ι (Fin (Fintype.card (ι × Fin K.d))) ℂ) (γ : _), LT.M.w196953 β γ K ∧ w943200 R β ∧ w943200 R γ
def w766331 (F : Sc) : Prop := ∀ (D : w063846) R 𝔱 y (l : w295602 D.n ℚ → ℂ) x (E : w559729), w812906 R D.L → D.w668408 𝔱 y → D.w481399 𝔱 = 𝔱 → w496833 R 𝔱 → x ∉ v015092 𝔱 →
  (∀ a ∈ 𝔱, ad D.L ℂ (v337716 (w729349 a)) *ᵥ x = l a • x ∧ l a ∈ E) → (∀ a ∈ 𝔱, w734571 R a → w123946 (F R) (l a)) ∧
    ∃ s : ℂ, s ≠ 0 ∧ w734571 (F R) (s • x) ∧ ∀ k, (s • x) k ∈ E
end w399838.w424436
