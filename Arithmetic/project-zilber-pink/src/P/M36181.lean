import P.M42450
import P.M13139
import P.M89331
import P.M79764
import P.M85176
import P.M31581

set_option autoImplicit false
noncomputable section
namespace w837530.H
open Matrix w581521 w175273 w175273.w892357
open w399838 (w524132 A w265480 w733626 w671894 w224615 w599178 w451509)
open w810138 (w478944 w814753 w499241)
open w810138.F (w357546)
def w387654 : Prop := ∀ (D : w063846) U y, D.w668408 U y → ∃ (H : w063846) (φ : Matrix (Fin D.n) (Fin H.n) ℚ), φ.rank = H.n ∧
  (∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) ∧ LinearMap.range φ.mulVecLin = D.w107538 U ∧ y - w343542 φ *ᵥ H.y₀ ∈ w398963 (U ⊓ D.w481399 U) ∧
  (fun x => w343542 φ *ᵥ x + (y - w343542 φ *ᵥ H.y₀)) '' H.X = D.v460018 U y
def w541595 : Prop := w234091.w159674 fun g D _ π => ∀ M 𝒯 R, w810138.w816164 g M 𝒯 → 3 ∣ M → w524132 R → g ≤ R → M ≤ R → D.n ≤ R →
  ∃ (Λ : _) (k m : ℕ) (H : _ → ℂ) (t : _ → w810138.w300491 g), w926680.w816164 D Λ (A 3 R) ∧ k + m ≤ A 3 R ∧ (∀ τ ∈ w499241 g, t (π τ) = τ) ∧
    (∀ y ∈ D.X, H y ≠ 0) ∧ w234091.w776886 D M Λ k fun y (I : Fin m → w810138.w529675 g M) => H y * ∏ l, w814753 M (t y) (I l)
def w720146 : Prop := ∀ (P κ : Type) [Fintype κ] X (θ : P → κ → ℂ) 𝒯 R Y Z, w810138.F.v827334 X θ 𝒯 → w524132 R → Fintype.card κ ≤ R → w810138.F.v556251 X (w357546 θ) Y →
  Maximal (fun W => w810138.F.w989219 X (w357546 θ) W ∧ W ⊆ Y) Z → (w671894 R fun z => ∃ p ∈ Y, w478944 (θ p) z) → w671894 (A 9 R) fun z => ∃ p ∈ Z, w478944 (θ p) z
def w538605 : Prop := ∀ g M, w056784.v080436 8 g M → ∀ r R, w056784.w863139 g r M R → ∀ (𝔥 : w810138.Lie (g + r)) T, w228282.w668408 𝔥 T → w228282.w117227 𝔥 R →
  w671894 (A 30 R) fun z => ∃ T' ∈ w810138.w059429 (w228282.w457624 g r M) (w228282.v460018 𝔥 T), w478944 (w228282.co M T') z
variable (F : ℕ → ℕ) (S : w911996)
def w726542 : Prop := ∀ D R, w224615 D R → ∀ U y, D.w668408 U y → (∃ n ≤ R, D.v699124 U n) →
  w671894 (F R) fun z => ∃ x ∈ w581521.w059429 (D.w499190 3) (D.v460018 U y), w478944 ((S.C D).θ 3 x) z
def w740424 : Prop := w387654 → ∀ F S, w265480 F → w451509 F S → w399838.w883958 F → w399838.w424436.w287672 F → w399838.w276988.w775187 F → w726542 (w733626 F) S
def w335350 : Prop := w234091.w159674 fun g D ρ π => ∀ M R, w056784.v080436 8 g M → w299695.E 95 M ≤ R → g ≤ R → w224615 D R → (∀ i, w599178 R (ρ (Pi.single i 1))) →
  ∃ G, w671894 (F R) G ∧ ∀ τ ∈ w499241 g, ∀ y ∈ D.X, ∀ a b, w478944 (w814753 M τ) a → w478944 ((S.C D).θ M y) b → (G (a, b) ↔ y ∈ w581521.w059429 (D.w499190 M) {π τ})
def w819412 : Prop := w541595 → w399838.w561525.w270881 → w399838.w561525.w177890 → w399838.w651187.w167898 → w399838.w651187.w299624 → w399838.w651187.w505216 → w399838.w651187.w821544 →
  ∀ F S, w265480 F → w451509 F S → w399838.w463310.w609263 F → w399838.w463310.w026662 F S → w335350 (w733626 F) S
def w970023 : Prop := w558999 fun g r B => ∀ R (l : B.L r) x, w753068 B R → g + r ≤ R → w668408 l x → w117227 l R → ∃ U, w668408 (l.1, U) x ∧ v460018 (l.1, U) x = v460018 l x ∧
  (∃ n ≤ F R, B.E.v699124 U n) ∧ ∀ γ, w228282.w419489 γ → ∀ η ∈ B.E.w499190 3, ∀ z ∈ B.X r, z.1 ∈ w810138.v089970 γ.1 '' w228282.v460018 l.1 x.1 →
    B.v687841 z ∈ v089970 η '' B.E.v460018 U (B.v687841 x) → ∃ k, w496948 k z ∧ w457948 k z ≤ w457948 l x ∧
      v460018 k z = {w ∈ B.X r | w.1 ∈ w810138.v089970 γ.1 '' w228282.v460018 l.1 x.1 ∧ B.v687841 w ∈ v089970 η '' B.E.v460018 U (B.v687841 x)}
def w501718 : Prop := ∀ F, w265480 F → w399838.w883958 F → w970023 (w733626 F)
def w785499 : Prop := w720146 → w538605 → w860035 → w740358.w523886 8 → w740358.w918180 8 → ∀ F S, w265480 F → w451509 F S → w726542 F S → w335350 F S → w970023 F → w943260 (w733626 F) S
end w837530.H
