import P.M06259

set_option autoImplicit false
noncomputable section
namespace w837530
open Matrix w581521 w175273 w175273.w892357
open w399838 (w524132 w123946 w671894 w224615)
open w810138 (w478944)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable (F : ℕ → ℕ) (S : w911996)
def w019768 : Prop := ∀ (D D' : w063846) R, w224615 D R → w224615 D' R → ∃ (E : w063846) (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n), w234091.w028215 e ∧ w224615 E (F R)
def w536742 : Prop := w662836 S 8 fun _ _ a _ R => ∀ σ : ℂ ≃+* ℂ, (∀ z, w123946 (F R) z → σ z = z) → ∀ x x', w810138.F.v089376 (a.B.X a.r) (a.θ S) σ x x' →
  ∃ u, (S.C a.B.E).w180751 σ (a.B.v687841 x) (a.B.v687841 x') u
def w143659 : Prop := ∀ g r R, w524132 R → g + r ≤ R → ∀ (𝔮 𝔫 w271382 : w810138.Lie (g + r)) (𝔲 w200115 : w228282.Sub r) T T', w228282.w642562.w886607 𝔲 → w228282.w642562.w886607 w200115 →
  w228282.v811615 𝔮 𝔫 w271382 w200115 → w228282.v482476 g 𝔲 ≤ 𝔫 → w228282.w668408 𝔮 T → w228282.w496948 𝔫 T → T' ∈ w228282.v460018 𝔫 T → w228282.w668408 w271382 T' → w228282.v460018 𝔫 T ⊆ w228282.v460018 (w228282.w240665 𝔲 T) T →
  w228282.w117227 𝔫 R → w228282.w642562.w903345 w200115 R T' →
    ∃ 𝔪, w228282.w496948 𝔪 T ∧ w228282.v482476 g 𝔲 ≤ 𝔪 ∧ w228282.v460018 𝔪 T ⊆ w228282.v460018 (w228282.w240665 𝔲 T) T ∧ w228282.w457948 𝔫 T < w228282.w457948 𝔪 T ∧ w228282.w117227 𝔪 (F R)
def w651064 : Prop := ∀ (D : w063846) R, w224615 D R → ∀ (U V : w508236 D.n) y, D.w496948 U y → D.w496948 V y → D.w496948 (U ⊔ V) y →
  (∃ n ≤ R, D.v699124 U n) → (∃ n ≤ R, D.v699124 V n) → ∃ n ≤ F R, D.v699124 (U ⊔ V) n
structure Sc {g r : ℕ} {B : w892357 g} {E' E₂ : w063846} {e' : Fin B.w878712.n ⊕ Fin B.E.n ≃ Fin E'.n} (h : w234091.w028215 e') (e₂ : Fin B.E.n ⊕ Fin E'.n ≃ Fin E₂.n)
    (l : B.L r) (𝔮 w271382 : w810138.Lie (g + r)) (w200115 : w228282.Sub r) (t : w295602 B.E.n ℤ) (b : ℕ) : Prop where
  sl : w228282.v811615 𝔮 l.1 w271382 w200115
  w524655 : ∀ y, B.E.w496948 l.2 y → ∃ y' ∈ B.E.v460018 l.2 y, w234091.w290982 B.E l.2 t y'
  sz : w117227 l b
  two : ∃ 𝔥 G, w228282.w117227 𝔥 b ∧ (∃ n ≤ b, E₂.v699124 G n) ∧ (∀ Y, w228282.w668408 𝔥 Y ↔ ∃ T T', Y = w228282.w228578 T T' ∧ w228282.w668408 𝔮 T ∧ w228282.w668408 w271382 T' ∧ T' ∈ w228282.v460018 l.1 T) ∧
    ∀ z z', v033979 B (B.up h) e₂ 𝔥 G z z' ↔ w228282.w668408 𝔮 z.1 ∧ w812906 l w271382 t z z'
def w820061 : Prop := w662836 S 6 fun g M a _ R => ∀ (E' E₂ : w063846) e' (h : w234091.w028215 (E := E') e') e₂, w234091.w028215 (E := E₂) e₂ → w224615 E' R → w224615 E₂ R →
  ∀ (l : a.B.L a.r) x, w496948 l x → w228282.v482476 g a.𝔲 ≤ l.1 → w117227 l R → ∃ 𝔟 𝔮 w271382 w200115, ∃ (w056375 : w228282.v974137 g a.r M w200115), ∃ t, w228282.w668408 𝔮 x.1 ∧ w228282.v482476 g a.𝔲 ≤ 𝔟 ∧
    w228282.v460018 𝔟 x.1 = w228282.v460018 l.1 x.1 ∧ w056784.w323743 w056375 (F R) ∧ Sc h e₂ (𝔟, l.2) 𝔮 w271382 w200115 t (F R)
def w731722 : Prop := w662836 S 9 fun g M a f R => ∀ w036708 (w767104 : w228282.v974137 g a.r M w036708) (B' : w892357 g) (E₂ : w063846) e₂ 𝔥 (G : w508236 E₂.n), w863139 ⟨a.r, w036708, w767104, B'⟩ R →
  w234091.w028215 (E := E₂) e₂ → w224615 E₂ R → w228282.w117227 𝔥 R → (∃ n ≤ R, E₂.v699124 G n) → (∀ X, w228282.w668408 𝔥 X → ∃ T T', X = w228282.w228578 T T') →
  w671894 (F R) fun w : (f.v657442.κ → ℂ) × (Fin w767104.n × Fin ((S.C B'.D).r M) → ℂ) => ∃ z z', v033979 a.B B' e₂ 𝔥 G z z' ∧
    w478944 (a.θ S z) w.1 ∧ w478944 (w529675.θ S ⟨a.r, w036708, w767104, B'⟩ z') w.2
def w600799 : Prop := w948981 (fun F S => w019768 F ∧ w943260 F S) w731722
def w923946 : Prop := w399838.K.w496632 → w948981 (fun F S => w019768 F ∧ w536742 F S ∧ w143659 F ∧ w651064 F ∧ w820061 F S ∧ w731722 F S ∧ w999565 F S ∧ w721227 F S) w651851
end w837530
