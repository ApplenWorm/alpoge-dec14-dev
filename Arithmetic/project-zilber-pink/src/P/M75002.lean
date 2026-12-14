import P.M33731
import P.M33513
import P.M04426
import P.M89331
import P.M27608
import P.M07759

set_option autoImplicit false
noncomputable section
namespace w837530.C
open w581521 w175273 w175273.w892357 MvPolynomial
open w399838 (A w524132 w224615 w599178 w583508 w265480 w886645 w733626)
open w399838.v999912 (V w720778)
open w810138 (w300491)
open w299695 (w476770 w548221 w929030)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def w746444 : Prop := ∀ g r a M b R, w299695.w767388 (g + 1) M b → b ≤ R → g + r + a ≤ R → ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
  (L : List (w920401.w523590 I)) (Y : (I → ℝ) → w300491 (g + r)) (z : (I → ℝ) → V a) (s : w929030 I), Fintype.card I ≤ A 9 R ∧ w548221 L 20 (A 9 R) ∧
  w399838.v999912.w615762.w053045 L z (A 9 R) ∧ (Function.Injective fun t => (Y t, z t)) ∧ (∀ t, Y t ∈ w228282.w982834 g r ∧ s t ≠ 0) ∧
  (∀ p, w056784.w334230 p → ∀ w ∈ w720778 a, ∃ t, Y t = p ∧ z t = w) ∧ (∀ i j, w476770 L (A 9 R) fun t => Y t i j) ∧
  ∀ k, w476770 L (A 9 R) fun t => s t * w228282.co M (Y t) k
def v834915 {g : ℕ} (r M : ℕ) (B : w892357 g) {κ : Type} (θ : w295602 B.D.n ℝ → κ → ℂ) (𝔉 : w295602 B.D.n ℝ → Prop) (n c : ℕ) : Prop :=
  ∀ (e : ℕ) (ι L β : Type) [Fintype ι] (Y : ℝ) (T : Finset (B.P r)) (v : B.P r → ι → ℤ) (f : β → MvPolynomial (w228282.w247873 g r M × κ) ℂ)
    (Q : L → MvPolynomial (ι ⊕ w228282.v297605 (g + r) ⊕ Fin B.D.n) ℂ), 0 < e → e ≤ n → Fintype.card ι ≤ n → 1 ≤ Y →
    (∀ k, w299695.w042895 Set.univ n (f k)) → (∀ l, (Q l).totalDegree ≤ n) →
    (∀ p ∈ T, w056784.w334230 p.1 ∧ 𝔉 p.2 ∧ (∀ k, eval (w228768 (w228282.co M) θ p) (f k) = 0) ∧
      (∀ l, eval (Sum.elim (fun i => (v p i : ℂ)) (v811181 p)) (Q l) = 0) ∧ ∀ i, |(v p i : ℝ)| ≤ Y) →
    c * Y ^ (1 / (e : ℝ)) < T.card → ∃ p ∈ T, ∃ p' ∈ T, ∃ (x : ℂ → B.P r) (d : ℂ → ι → ℂ), w676963 x ∧ w810138.w750543 d ∧ x 0 = p ∧
      (d 0 = fun i => (v p' i : ℂ)) ∧ w810138.w890648 1 d ∧ ∀ t ∈ Metric.ball (0 : ℂ) 1,
        (∀ k, eval (w228768 (w228282.co M) θ (x t)) (f k) = 0) ∧ ∀ l, eval (Sum.elim (d t) (v811181 (x t))) (Q l) = 0
def w243048 : Prop := ∀ g r (B : w892357 g) (μ : ℕ × ℕ), ∃ (L : Type) (Q : L → MvPolynomial (w175273.N.w529675 B r ⊕ w228282.v297605 (g + r) ⊕ Fin B.D.n) ℂ),
  (∀ l, (Q l).totalDegree ≤ (μ.1 + μ.2 + 2) * 3) ∧ ∀ d, ∀ x ∈ B.X r, (∀ l, eval (Sum.elim d (v811181 x)) (Q l) = 0) ↔ w175273.N.w287700 μ d x
variable (F : ℕ → ℕ) (S : w911996)
def w596875 : Prop := ∀ g M, w056784.v080436 6 g M → ∀ r (B : w892357 g) R, w056784.w863139 g r M R → w224615 B.D R → v834915 r M B ((S.C B.D).θ M) (w583508 B.D R) R (F R)
def w644555 : Prop := (∀ (D D' E : w063846) e R y y', w234091.w028215 (E := E) e → w224615 D R → w224615 D' R → w583508 D R y → w583508 D' R y' → w583508 E (F R) (w234091.v780494 e y y')) ∧
  ∀ g (D : w063846) ρ π R (τ : w300491 g), w234091.w568521 D ρ π → g ≤ R → w224615 D R → (∀ i, w599178 R (ρ (Pi.single i 1))) → w810138.v354052 (1 / R) τ →
    w583508 D (F R) (π τ)
def w669432 : Prop := ∀ g r (B : w892357 g) R, g + r ≤ R → w753068 B R → ∀ (N : ℕ) (l : B.L r) p, 1 ≤ N → w228282.w869835 (1 / R) p.1 → w583508 B.D R p.2 →
  w668408 l p → w117227 l N → ∃ v, w175273.N.w704127 l (F R * N ^ F R) v
def w842405 : Prop := w228282.w357124 → w581521.F.w311857 → w265480 F → w399838.w883958 F → w644555 F → w669432 (w733626 F)
def w776404 : Prop := w746444 → w886645 F → w399838.v999912.w296383 F → w399838.w463310.w260610 F S → w596875 (w733626 F) S
def w879594 : Prop := w243048 → w265480 F → w596875 F S → w644555 F → w669432 F → w928044 (w733626 F) S ∧ w802649 (w733626 F) S
end w837530.C
