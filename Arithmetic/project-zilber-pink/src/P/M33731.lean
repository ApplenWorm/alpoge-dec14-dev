import P.M36625
import P.M71857

set_option autoImplicit false
noncomputable section
namespace w837530
open w581521 w175273 w175273.w892357 MvPolynomial
open w399838 (w224615)
open w175273.J (w403562)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable (F : ℕ → ℕ) (S : w911996)
def w712905 {g : ℕ} (r : ℕ) (B B' : w892357 g) (B₂ : w892357 (g + g)) (e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n) {E₂ : w063846}
    (e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n) (c : ℕ) : Prop := ∀ G : w508236 E₂.n, ∃ U : w508236 B₂.E.n,
  (∀ N y, E₂.w496948 G y → E₂.v699124 G N → ∃ N' ≤ (N + 2) ^ c, B₂.E.v699124 U N') ∧
    ∀ 𝔥 (x : B.P r) (x' : B'.P r), w668408 (B := B₂) (𝔥, U) (w228282.w228578 x.1 x'.1, w234091.v780494 e x.2 x'.2) ↔ v033979 B B' e₂ 𝔥 G x x'
def w300439 : Prop := ∀ g r (B B' : w892357 g) (B₂ : w892357 (g + g)) e (E₂ : w063846) e₂ R, w234091.w028215 (E := B₂.D) e → w234091.w028215 (E := E₂) e₂ → g ≤ R →
  w753068 B R → w753068 B' R → w753068 B₂ R → w224615 E₂ R → w712905 r B B' B₂ e e₂ (F R)
def w161625 : Prop := ∀ F S, w028937 F S → w300439 (w399838.w733626 F)
def w802649 : Prop := w662836 S 6 fun g M a _ R => ∀ (B₂ : w892357 (g + g)) (e₂ : Fin a.B.D.n ⊕ Fin a.B.D.n ≃ Fin B₂.D.n) (s : a.B.P a.r), w234091.w028215 e₂ →
  w753068 B₂ R → w056784.w334230 s.1 → w399838.w583508 a.B.D R s.2 → ∀ (e : ℕ) (β : Type) (N : ℕ) (T : Finset (a.B.P a.r)) (l : a.B.P a.r → B₂.L (a.r + a.r))
  (f : β → MvPolynomial (w228282.w247873 g a.r M × Fin ((S.C a.B.D).r M)) ℂ), 0 < e → e ≤ R → 1 ≤ N → (∀ k, w299695.w042895 Set.univ R (f k)) →
  (∀ p ∈ T, w056784.w334230 p.1 ∧ w399838.w583508 a.B.D R p.2 ∧ w668408 (l p) (w403562 e₂ s p) ∧ w117227 (l p) N ∧
    ∀ k, eval (w228768 (w228282.co M) ((S.C a.B.D).θ M) p) (f k) = 0) →
  F R * (N : ℝ) ^ (1 / (e : ℝ)) < T.card → ∃ p ∈ T, ∃ p' ∈ T, ∃ x : ℂ → a.B.P a.r, w676963 x ∧ x 0 = p ∧ w403562 e₂ s p ∈ v460018 (l p') (w403562 e₂ s p') ∧
    (∀ t ∈ Metric.ball (0 : ℂ) 1, ∀ k, eval (w228768 (w228282.co M) ((S.C a.B.D).θ M) (x t)) (f k) = 0) ∧
    ∀ k, w496948 k (w403562 e₂ s p) → (∀ t ∈ Metric.ball (0 : ℂ) 1, w403562 e₂ s (x t) ∈ v460018 k (w403562 e₂ s p)) →
      w810138.w890648 (1 + w457948 (k ⊓ l p') (w403562 e₂ s p)) fun t => v811181 (x t)
def w733389 : Prop := w948981 (fun F S => w019768 F ∧ w300439 F ∧ w928044 F S ∧ w802649 F S) w033789
end w837530
