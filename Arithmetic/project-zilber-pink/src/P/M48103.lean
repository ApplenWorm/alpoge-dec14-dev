import P.M35156
import P.M73946

set_option autoImplicit false
noncomputable section
namespace w175273
open Matrix w581521 w892357
open w810138.F (w357546)
def w790361 : Prop := w558999 fun _ r B => ∀ P (c : ℝ), 0 < c → ∃ (c' : ℝ) (F : Set (w473129 B.E.n × B.D.w498032)), 0 < c' ∧ F.Finite ∧
  ∀ x : B.P r, w228282.w869835 c x.1 → B.D.v035323 P c x.2 → ∃ p ∈ F, v035323 p.1 p.2 c' x
def w385744 : Prop := w234091.w335149 fun D D' E e => ∀ P P' (c : ℝ), 0 < c → ∃ (Q : w473129 E.n) (c' : ℝ), 0 < c' ∧
  ∀ y y', D.v035323 P c y → D'.v035323 P' c y' → E.v035323 Q c' (w234091.v780494 e y y')
def w038654 : Prop := ∀ g, w810138.w143928 fun M => 3 ∣ M → ∀ L M', 0 < L → M ∣ L → 0 < M' → M ∣ M' → ∀ r (B : w892357 g) (κ κ' : Type) [Fintype κ] [Fintype κ']
  (θ : w295602 B.D.n ℝ → κ → ℂ) (θ' : w295602 B.D.n ℝ → κ' → ℂ) 𝒯 w942810, B.D.Base M θ 𝒯 → B.D.Base M' θ' w942810 → ∀ W,
    w810138.F.v556251 (B.X r) (w357546 (w228768 (w228282.co M) θ)) W ↔ w810138.F.v556251 (B.X r) (w357546 (w228768 (w228282.co L) θ')) W ∧ w059429 M W = W
def w610082 : Prop := w139441 fun _ D μ₀ => ∀ Γ W, v724242 D μ₀ Γ → (w810138.F.v556251 (v202846 D μ₀) (w382262 D μ₀ Γ) W ↔
  w810138.F.v556251 (v202846 D μ₀) (w382262 D.v906890 μ₀ Γ) W ∧ w228282.v954721 (Eqv D Γ) W = W)
def w538807 : Prop := ∀ (D : w063846) y, ∀ γ ∈ D.w499190 3, (∀ (n : ℕ) (x : Fin n → w427199 D.n ℤ) V, D.v970510 V y → w399875.Stab (w399875.w387423 y y) (Set.range x) →
    (∀ a ∈ D.pp y, a ∈ w398963 V ↔ ∀ z : w427199 D.n ℝ, (∀ i, Commute (w399875.w678029 (x i)) z) → w399875.w387423 a a z = 0) →
    (∀ i, w399875.w678029 (γ.1 * x i * (γ⁻¹).1) ∈ w399875.w869456 (Set.range x)) → V.map (w430843 γ).mulVecLin = V) ∧
  ∀ v w, w345746 D y v w → w345746 D (v089970 γ y) (γ.1 * v * (γ⁻¹).1) (γ.1 * w * (γ⁻¹).1)
end w175273
