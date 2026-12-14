import P.M36625

set_option autoImplicit false
noncomputable section
namespace w837530
open w581521 w175273 w175273.w892357
variable (F : ℕ → ℕ) (S : w911996)
def w563189 : Prop := w662836 S 6 fun _ M a _ R => ∀ (l : a.B.L a.r) V (T : Finset (a.B.P a.r)),
  w299695.w981314 (a.B.X a.r) (w228768 (w228282.co M) ((S.C a.B.D).θ M)) Set.univ R V →
  (∀ p ∈ T, w056784.w334230 p.1 ∧ w399838.w583508 a.B.D R p.2 ∧ w668408 l p ∧ p ∈ V) → F R < T.card →
    ∃ x : ℂ → a.B.P a.r, w676963 x ∧ x 0 ∈ T ∧ ∀ t ∈ Metric.ball (0 : ℂ) 1, x t ∈ V ∧ w668408 l (x t)
def w644555 : Prop := ∀ g r (B : w892357 g) R, g ≤ R → w753068 B R → ∀ x : B.P r, w056784.w334230 x.1 → w399838.w583508 B.D R x.2 → w399838.w583508 B.E (w299695.E 9 R) (B.v687841 x)
def w516950 : Prop := w948981 w563189 w455825
end w837530
