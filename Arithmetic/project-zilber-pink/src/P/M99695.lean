module
public import P.M97227
public import P.M34458
public import P.M25131
public import P.M51880
public import P.M93060
public import P.M56492
public import P.M34394

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w198344.w131175
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584 w883580.Field.v690086.w993584.w198344

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w666792 (w : w178017 L) (p : v921748 L) (g : w328301) (y : w.W.M.F) :
    w.w420401 p (g • y) = g • w.w420401 p y := by
  rw [w058570.v050755 w.W, w058570.v050755 (w.A.res p.1.P)]
  exact v166225.w925127 w.tov166225 p g y

theorem w125609 (w : w178017 L) {I I' : Finset v642603} {y : w.W.M.F} {x : w142571 v642603}
    (hy : w964890 I y) (hx : x.w892331 I') (hxp : x.v818032) (hd : Disjoint I I') : w530770 y (w.W.F x) = 0 := by
  haveI := w.toExt.w175832
  rw [w044525]
  exact w450247 (W := w.W) hd.symm (w090610 hxp) (w731240 hx) hy

theorem w273765 (w : w178017 L) (p : v921748 L) {I I' : Finset v642603} {y : w.W.M.F} {x : w142571 v642603}
    (hy : w964890 I y) (hx : x.w892331 I') (hxp : x.v818032) (hd : Disjoint I I') :
    w530770 ((w.A.res p.1.P).F x) (w.w420401 p y) ≤ 0 := by
  obtain ⟨σ, J, hc, -⟩ := w235487 hd ∅
  have hfix : ∀ i, σ i • w.w420401 p y = w.w420401 p y := by
    intro i
    rw [← w666792 w p]
    congr 1
    refine hy (σ i) (I' ∪ J i) (w617952.renaming (hc.w800454 i)).1 ?_
    refine Finset.disjoint_union_right.2 ⟨hd, ?_⟩
    exact (Finset.disjoint_of_subset_right Finset.subset_union_left (hc.w215328 i)).symm
  have hip : ∀ i, w530770 (σ i • (w.A.res p.1.P).F x) (w.w420401 p y) = w530770 ((w.A.res p.1.P).F x) (w.w420401 p y) := by
    intro i
    conv_lhs => rw [← hfix i]
    simp only [w058570.v050755, w058570.w808764]
  have hc' : w986132 ∅ I' σ J :=
    { w306285 := Finset.disjoint_empty_left _
      w800454 := hc.w800454
      w215328 := fun k => by
        rw [Finset.empty_union]
        exact Finset.disjoint_of_subset_right Finset.subset_union_right (hc.w215328 k)
      w821279 := hc.w821279 }
  refine w913720 (D := w225675 ((w.A.res p.1.P).F x) * w225675 (w.w420401 p y)) fun N hN => ?_
  have hsum := w778921 (fun i => σ i • (w.A.res p.1.P).F x) N (w.w420401 p y)
  simp only [hip, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  rw [w889522] at hsum
  have hn := w103891 (X := (w.A.res p.1.P).M.F) hc' (w090610 (W := w.A.res p.1.P) hxp)
    (w731240 (W := w.A.res p.1.P) hx) hN
  calc (N : ℝ) * w530770 ((w.A.res p.1.P).F x) (w.w420401 p y)
      ≤ w530770 (w903466.w502595 (fun i => σ i • (w.A.res p.1.P).F x) N) (w.w420401 p y) := hsum
    _ ≤ w225675 (w903466.w502595 (fun i => σ i • (w.A.res p.1.P).F x) N) * w225675 (w.w420401 p y) :=
        (le_abs_self _).trans (w248048 _ _)
    _ ≤ w225675 ((w.A.res p.1.P).F x) * √N * w225675 (w.w420401 p y) := by
      rw [← w464195]
      exact mul_le_mul_of_nonneg_right hn (by unfold w225675; exact dist_nonneg)
    _ = w225675 ((w.A.res p.1.P).F x) * w225675 (w.w420401 p y) * √N := by ring

theorem w519600 (w : w178017 L) (p : v921748 L) {y z : w.W.M.F} (h0 : w530770 y z = 0)
    (h1 : w530770 (w.w420401 p y) (w.w420401 p z) = 0) : w.w420401 p (y ⊞₂ z) = w.w420401 p y ⊞₂ w.w420401 p z := by
  have hdist : dist (w.w420401 p y) (w.w420401 p z) = dist y z := by
    have h2 : dist (w.w420401 p y) (w.w420401 p z) ^ 2 = dist y z ^ 2 := by
      rw [v758105, v758105, (v166225.w194888 w.tov166225 p y).2, (v166225.w194888 w.tov166225 p z).2, h0, h1]
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h2
  have hlip : LipschitzWith 1 (w.w420401 p) :=
    LipschitzWith.of_dist_le_mul fun a b => by simpa using v166225.w586893 w.tov166225 p a b
  exact w191633 hlip (fun a u => (w.res p).w817772 a u) hdist

theorem w794591 (w : w178017 L) (p : v921748 L) {Γ Δ : Type} {w248530 : w131897 → Γ} {Z : w131897 → Δ} {y : w.W.M.F}
    (hy : w080701.v050344 w248530 y) (hc : y.v463997 = 0) (hind : Indep w248530 Z) (w512847 : Loc Z) :
    w.w420401 p (y ⊞₂ w851296 w.W Z) = w.w420401 p y ⊞₂ w851296 (w.A.res p.1.P) Z := by
  obtain ⟨g, I, I', hd, hX, hW'⟩ := w894829.w731748 hind
  have w503237 : Loc (w205776 g Z) := ⟨I', hW'⟩
  have hon : (w142571.F (Setoid.ker (w205776 g Z))).w892331 I' := w142571.w861120 (w080701.w736670.1 hW')
  have w243587 : (w142571.F (Setoid.ker (w205776 g Z))).v818032 := w437213 w503237
  have w372514 : w964890 I (g • y) := by
    intro h I'' w994600 hdisj
    have w023880 : w205776 (g⁻¹ * h * g) w248530 = w248530 := by
      rw [w046331.w514767, w046331.w514767, w080701.Renaming.w238273 w994600 hdisj.symm hX,
        w046331.w455801]
    have := hy (g⁻¹ * h * g) w023880
    rw [mul_smul, mul_smul] at this
    have h2 := congrArg (g • ·) this
    simpa [smul_smul] using h2
  have hq : w530770 (g • y) (w.W.F (w142571.F (Setoid.ker (w205776 g Z)))) = 0 := w125609 w w372514 hon w243587 hd
  have h0 : w530770 (w.w420401 p (g • y)) ((w.A.res p.1.P).F (w142571.F (Setoid.ker (w205776 g Z)))) = 0 := by
    refine le_antisymm ?_ ?_
    · rw [w044525]
      exact w273765 w p w372514 hon w243587 hd
    · have := (w.res p).w191662 (g • y) (w.W.F (w142571.F (Setoid.ker (w205776 g Z))))
      change w530770 _ _ ≤ w530770 (w.w420401 p _) (w.w420401 p _) at this
      rwa [hq, v166225.w576876 w.tov166225 p _ w243587] at this
  have w418967 : w.w420401 p (w851296 w.W (w205776 g Z)) = w851296 (w.A.res p.1.P) (w205776 g Z) := w405871 w.tov166225 p w503237
  have key : w.w420401 p (g • y ⊞₂ w851296 w.W (w205776 g Z)) = w.w420401 p (g • y) ⊞₂ w851296 (w.A.res p.1.P) (w205776 g Z) := by
    rw [w519600 w p ?_ ?_, w418967]
    · simpa only [w851296] using hq
    · rw [w418967]
      simpa only [w851296] using h0
  have w266882 : ∀ {K : Type} [Field K] (V : w058570 K) (u : V.M.F),
      g⁻¹ • (g • u ⊞₂ w851296 V (w205776 g Z)) = u ⊞₂ w851296 V Z := by
    intro K _ V u
    rw [← w700113 g w512847, w058570.v050755 V g⁻¹, w058570.w648701]
    simp only [← w058570.v050755, inv_smul_smul]
  rw [← w266882 w.W y, w666792 w p, key, w666792 w p, w266882 (w.A.res p.1.P)]

end w883580.Field.v690086.w993584.w198344.w131175
