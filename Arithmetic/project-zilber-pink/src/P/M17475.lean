module
public import P.M37220
import P.M22351

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section
open scoped NNReal
noncomputable section
namespace w357961.w534253.w357961.w560388
open _root_.w357961
open w903466 w080701
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ} {D : v873289 W} {η l η' l' : ℝ} {G : w583508 W j}

private theorem w848454 {q y : w583508 W (j + 1)} (hq : Eqv q) (hy : Eqv y)
    {E₁ E₂ : w131897 → ZMod (p ^ (j + 1))} (hE : w369767 (v908891 E₁ E₂)) (σ : w328301) :
    w501155 q y (w205776 σ E₁) (w205776 σ E₂) = fun s => σ • w501155 q y E₁ E₂ s := by
  funext s
  rw [eq_comm, w501155, w497732, hq σ _ (w418397 hE s).1.v206528, hy σ _ (w418397 hE s).1.snd]
  cases s <;> rfl

theorem w595987 [W.IsDense] (O : w787681 D η l G) (h : w080701.w478944 p η l)
    (hG : w767388 D η l j G) (h' : w080701.w478944 p η' l') {S : Set ℝ} (hS : MeasurableSet S)
    (hA : w247121 η' l' ⊆ S) {x : w583508 W (j + 1)}
    (hx : O.Lift l'.toNNReal (S.indicator fun _ => l'.toNNReal) x) :
    ∃ q, O.Lift (w452652 η' l') (v034202 η' l') q ∧ ∀ E₁ E₂, w369767 (v908891 E₁ E₂) →
      v036057 W (v384309 η' l')
              (v812354 p (w070878 p) (w501155 x (fun E => l'.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
        w501155 q (fun E => w452652 η' l' • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨g, hg⟩ := w352282.w894557 (j := j) h
  obtain ⟨w225239, w471001, hb⟩ := w352282.w763846 h'
  have hu := w346257.w482450 h hG hb hS hx hg
  obtain ⟨Φ, hΦ⟩ := w346257.w645728 h hG h' hb hS hA hu
  have hq := hΦ.lift h hG h' hu
  refine ⟨_, hq, fun E₁ E₂ hE => ?_⟩
  have pl := w352282.w988908 g zero_ne_one
  obtain ⟨σ, rfl, rfl⟩ := pl.w058781 hE
  rw [w848454 hx.w228972.eqv (w787681.w099306 h hG O _).w228972.eqv pl, ← w862898,
    w848454 hq.w228972.eqv (w787681.w099306 h hG O _).w228972.eqv pl,
    ← w918049 σ (hu.fix.w982659 w352282.w000708.v206528.1), hΦ.cut (hΦ.v062926 h hG)]
  beta_reduce; congr 1
  rw [← hq.w150457 h hG pl (w352282.w252377 p j) (w352282.w282015 h) ((6 : ZMod p) : OnePoint _)
    (by simp only [w352282.w252377, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val', w352282.w174063, mul_one]
        exact w352282.w654768 6)]
  simp only [w439512.w186611, w352282.w252377, Matrix.of_apply, Matrix.cons_val', one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    ← hg.w113641, ← hg.w901984]
  have w293067 : w963006 (w352282.w694725 p j 0) (w831599 (w352282.w694725 p j 0) Φ) (w352282.w694725 p j 0) = w831599 _ Φ :=
    (w621449 (w439512.w575947 0) (w304560 (w140289 _).1 (w140289 _).2 Φ).1).2
  rw [w293067, w661912]
  exact hΦ.split h hG

end w357961.w534253.w357961.w560388
