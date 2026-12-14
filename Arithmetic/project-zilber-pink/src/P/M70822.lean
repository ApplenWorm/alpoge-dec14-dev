module

public import P.M37220

import P.M16398
import P.M61145

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w534253.w357961.w080701
open _root_.w357961 _root_.w357961.w080701

open w903466 v767560

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ} {D : v873289 W} {η l : ℝ} {G : w583508 W j}
  [W.IsDense]

theorem w787681.w282144 (O : w787681 D η l G) (h : w478944 p η l) (hG : w767388 D η l j G)
    {S : Set ℝ} (hS : MeasurableSet S) (hA : w247121 η l ⊆ S) {x : w583508 W (j + 1)}
    (hx : O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) :
    ∃ q, O.Lift (w452652 η l) (v034202 η l) q ∧ ∀ E₁ E₂, w369767 (v908891 E₁ E₂) →
      v036057 W (v384309 η l)
              (v812354 p (w070878 p) (w501155 x (fun E => l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
        w501155 q (fun E => w452652 η l • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨w225239, w471001, hb⟩ := w352282.w763846 h
  obtain ⟨g, hg⟩ := w352282.w894557 (j := j) h
  have hu := w352282.w482450 h hG hb hS hx hg
  obtain ⟨Φ, hΦ⟩ := w352282.w645728 h hG hb hS hA hu
  have hq := hΦ.lift h hG hu
  refine ⟨_, hq, fun E₁ E₂ hE => ?_⟩
  have h₀ := w352282.w988908 g (a := 0) (b := 1) (by decide)
  obtain ⟨σ, rfl, rfl⟩ := w369767.w058781 h₀ hE
  have hG' := (w352282.w231176 h hG).eqv.smul
  have hF : v050344 (w352282.w694725 p j 0) (w831599 (w352282.w694725 p j 0) Φ) :=
    v767560.w441289 ((w140289 _).1.w014900 (w140289 _).2) Φ
  have hl := hq.w150457 h hG h₀ _ (w352282.w282015 h) (6 : ZMod p)
    (show w117678 p 0 (w352282.w321856 j (6 : ZMod p)) = 6 * w117678 p 0 1 by
      rw [w352282.w174063, mul_one]; exact w352282.w654768 6)
  rw [← w159237.w719615 hq.w228972.eqv (hG' _) h₀, ← hl, hg.w325211, hg.w317746,
    (w621449 (w250976.1 (w250976.1 w352282.w000708).1).1 hF).2]
  rw [show w501155 x _ (w205776 σ _) (w205776 σ _) = fun v => σ • w501155 x _ _ _ v from
    funext fun v => (w159237.w719615 hx.w228972.eqv (hG' _) h₀ σ v).symm, ← w862898,
    ← w918049 _ (v050344.w982659 hu.fix (w250976.1 w352282.w000708).1.1),
    hΦ.cut (hΦ.v062926 h hG), w903466.w661912, ← hΦ.split h hG]

end w357961.w534253.w357961.w080701
