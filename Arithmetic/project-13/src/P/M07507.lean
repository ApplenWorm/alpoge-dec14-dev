import P.M69044
import P.M66969

section
open scoped NNReal
noncomputable section
namespace w439130.E.w999802
open w357961 w903466 w080701
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ} {D : v873289 W} {η l η' l' : ℝ} {G : w583508 W j}
  [W.IsDense]

theorem w560844 (O : w787681 D η l G) (h : w080701.w478944 p η l) (hG : w767388 D η l j G)
    (h' : w080701.w478944 p η' l') {S : Set ℝ}
    (hS : MeasurableSet S) {x : w583508 W (j + 1)}
    (hx : O.Lift l'.toNNReal (S.indicator fun _ => l'.toNNReal) x) :
    ∃ q, O.Lift (w452652 η' l') (S.indicator (v034202 η' l')) q ∧ ∀ E₁ E₂, w369767 (v908891 E₁ E₂) →
      v036057 W (v384309 η' l') (v812354 p (w070878 p) (w501155 x (fun E => l'.toNNReal • G.up (j + 1) E) E₁ E₂)
              (6 : ZMod p)) =
        w501155 q (fun E => w452652 η' l' • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨w225239, w471001, hb⟩ := w080701.w352282.w763846 h'
  obtain ⟨g, hg⟩ := w080701.w352282.w894557 (j := j) h
  let K : v468098.w652976 := ⟨S, hS⟩
  have hu := w560388.w346257.w482450 h hG hb hS hx hg
  obtain ⟨Φ, hΦ⟩ := v468098.w645728 (K := K) h hG h' hb hu
  have hq := hΦ.lift h hG h' hu
  refine ⟨_, hq, fun E₁ E₂ hE => ?_⟩
  have w636585 := w080701.w352282.w988908 g zero_ne_one
  have base := hq.w150457 h hG w636585 _ (w080701.w352282.w282015 h) (6 : ZMod p)
    ((w080701.w352282.w654768 6).trans
        ((mul_one _).symm.trans (congrArg _ w080701.w352282.w174063.symm)))
  have fix : v050344 (w080701.w352282.w694725 p j 0) (w831599 (w080701.w352282.w694725 p j 0) Φ) :=
      (w304560 (w140289 _).1 (w140289 _).2 Φ).1
  rw [hg.w325211, hg.w317746, (w621449 (w080701.w352282.w288083 0).w405995 fix).2, w661912,
      ← hΦ.split h hG] at base
  obtain ⟨σ, hσ⟩ := w080701.w352282.w855205 w636585 hE
  obtain rfl : w205776 σ (w864189 (v099498 g 0)) = E₁ := funext fun ω => congrArg Prod.fst (congrFun hσ ω)
  obtain rfl : w205776 σ (w864189 (v099498 g 1)) = E₂ := funext fun ω => congrArg Prod.snd (congrFun hσ ω)
  have move : ∀ {x : w583508 W (j + 1)} (c : ℝ≥0), Eqv x → ∀ s : OnePoint (ZMod p),
      σ • w501155 x (fun E => c • G.up (j + 1) E) (w864189 (v099498 g 0)) (w864189 (v099498 g 1)) s =
        w501155 x (fun E => c • G.up (j + 1) E) (w205776 σ (w864189 (v099498 g 0))) (w205776 σ (w864189 (v099498 g 1))) s :=
                fun c hx s => by
    obtain ⟨u, u', -⟩ := w250976.1 (w418397 w636585 s).1
    rw [w501155, w497732, hx σ _ u, (w080701.w352282.w238697
        (w080701.w352282.w231176 h hG) c).eqv σ _ u']
    cases s <;> rfl
  rw [← move _ hq.w228972.eqv, ← (hΦ.cut (hΦ.v062926 h hG)).trans base,
    w918049 σ (hu.fix.w982659 (w080701.w352282.w928487 zero_ne_one).w405995.1), w862898]
  simp only [move _ hx.w228972.eqv]

end w439130.E.w999802
