module
public import P.M02596
import P.M00392

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560

namespace w560912
variable {L : Type*} [w694147 L]

theorem w904440 (hm : v296260 L = 1) (x y : w560912 L) : IsProbabilityMeasure (w663959 x y) :=
  ⟨by rw [← ofReal_measureReal (measure_ne_top _ _), w650176, hm, ENNReal.ofReal_one]⟩

theorem w693782 {t : ℝ≥0} (ht : t ≠ 0) (x y : w560912 L) :
    w663959 (t • x) (t • y) = (w663959 x y).map fun z => (t : ℝ) • z := by
  rw [v050755, v050755, w895427]
  rfl

theorem w503308 (hm : v296260 L = 1) : w663959 (0 : w560912 L) 0 = Measure.dirac 0 :=
  w562734 _ _ fun a b => by
    rw [Measure.real, Measure.dirac_apply' _ (measurableSet_Ici.prod measurableSet_Ici), w767154, w767154]
    by_cases h : a ≤ 0 ∧ b ≤ 0
    · rw [Set.indicator_of_mem (show (0 : ℝ × ℝ) ∈ Ici a ×ˢ Ici b from h)]
      simp only [h.1, h.2, ↓reduceIte, inf_idem, Pi.one_apply, ENNReal.toReal_one]
      exact hm.symm
    · rw [Set.indicator_of_notMem (show (0 : ℝ × ℝ) ∉ Ici a ×ˢ Ici b from h), ENNReal.toReal_zero]
      rcases not_and_or.1 h with h | h <;> simp [h, w694147.val_bot]
end w560912

private theorem w677492 {c c' : ℕ} (h : c ≠ c') (I : Finset v642603) :
    Disjoint (I.image (v642603.v602423 c)) (I.image (v642603.v602423 c')) :=
  Finset.disjoint_left.2 fun n hn hn' => by
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
    obtain ⟨m', -, e⟩ := Finset.mem_image.1 hn'
    exact h (v642603.w613597 e).1.symm

namespace w722610
variable (P : w722610) {I : Finset v642603} {x x' : w142571 v642603}

instance (x x' : w142571 v642603) : IsProbabilityMeasure (w560912.w663959 (P.F x) (P.F x')) :=
  w560912.w904440 (L := P.M.Sub Unit) P.rep.mass _ _

theorem w509902 (hx : x.v818032) (hx' : x'.v818032) (g : w354531 v642603) :
    w560912.w663959 (P.F (x.move g.1)) (P.F (x'.move g.1)) = w560912.w663959 (P.F x) (P.F x') := by
  obtain ⟨a, hlg, ha⟩ := P.rep.w677320 w982588 P.model P.gen
  refine w560912.w562734 _ _ fun s t => ?_
  rw [w560912.w076839, ← ha g x s hx, ← ha g x' t hx', ← map_inf ((a.hom g).app Unit)]
  exact (hlg g Unit _).symm

theorem w961050 (hx : x.w892331 I) (hx' : x'.w892331 I) (c : ℕ) {w : ℝ} (hw : 0 < w) :
    w560912.w663959 (P.F ((x.v003468 c).v563462 w)) (P.F ((x'.v003468 c).v563462 w)) =
      (w560912.w663959 (P.F x) (P.F x')).map fun z => w • z := by
  obtain ⟨g, -, -, hg⟩ := w828516 c I
  have ne : w.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hw).ne'
  have w414092 : ∀ y : w142571 v642603, y.w892331 I → P.F ((y.v003468 c).v563462 w) = w.toNNReal • P.F (y.move g.1) :=
    fun y hy => by
      have h := P.rep.w414092 w982588 P.model (w982588.move ⟨I, hy⟩ g.2) ne
      rw [hg y hy]
      rwa [Real.coe_toNNReal _ hw.le] at h
  rw [w414092 x hx, w414092 x' hx', w560912.w693782 ne, P.w509902 ⟨I, hx⟩ ⟨I, hx'⟩, Real.coe_toNNReal _ hw.le]

theorem w297624 {I' : Finset v642603} {y y' : w142571 v642603} (hx : x.w892331 I) (hx' : x'.w892331 I) (hy : y.w892331 I')
    (hy' : y'.w892331 I') (hd : Disjoint I I') : w560912.w663959 (P.F (x.add y)) (P.F (x'.add y')) =
      ((w560912.w663959 (P.F x) (P.F x')).prod (w560912.w663959 (P.F y) (P.F y'))).map fun p => p.1 + p.2 := by
  have gen : ∀ {z : w142571 v642603} {A : Finset v642603}, z.w892331 A → ∀ a,
      (P.F z).step a ∈ {S | v747052.v968609 (w127576 w142571.v818032 P.F A) Unit S} :=
    fun hz a => v747052.v968609.gen ⟨_, a, ⟨_, hz⟩, hz, rfl⟩
  rw [P.add I I' x y hx hy hd, P.add I I' x' y' hx' hy' hd]
  exact w322504.Indep.w693026 (P.prod.v255836 hd) (v747052.w192405 _) (v747052.w192405 _) P.rep.mass (gen hx) (gen hy) (gen hx')
    (gen hy')

theorem w793837 (hx : x.w892331 I) (hx' : x'.w892331 I) {J : Type} [Fintype J] [DecidableEq J] {c : J → ℕ}
    (hc : Function.Injective c) {w : J → ℝ} (hw : ∀ k, 0 < w k) (s : Finset J) :
    w560912.w663959 (P.F (w142571.v078602 s fun k => (x.v003468 (c k)).v563462 (w k)))
        (P.F (w142571.v078602 s fun k => (x'.v003468 (c k)).v563462 (w k))) =
      (Measure.pi fun _ : J => w560912.w663959 (P.F x) (P.F x')).map fun ω => ∑ k ∈ s, w k • ω k := by
  have on : ∀ {z : w142571 v642603}, z.w892331 I → ∀ t : Finset J,
      (w142571.v078602 t fun k => (z.v003468 (c k)).v563462 (w k)).w892331 (t.biUnion fun k => I.image (v642603.v602423 (c k))) :=
    fun hz t => w142571.w534032 _ _ _ (fun k _ => (hz.v003468 _).v563462 (hw k))
      fun k _ k' _ hk => w677492 (hc.ne hk) I
  induction s using Finset.induction_on with
  | empty =>
    rw [w142571.v022271, w142571.v022271, P.rep.zero, w560912.w503308 (L := P.M.Sub Unit) P.rep.mass]
    simp only [Finset.sum_empty]
    rw [Measure.map_const, measure_univ, one_smul]
  | insert k t hk ih =>
    rw [w142571.v801870, w142571.v801870, w176626 _ w hk, ← ih, ← P.w961050 hx hx' (c k) (hw k)]
    refine P.w297624 ((hx.v003468 _).v563462 (hw k)) ((hx'.v003468 _).v563462 (hw k)) (on hx t) (on hx' t) ?_
    refine (Finset.disjoint_biUnion_right _ _ _).2 fun k' hk' => w677492 (hc.ne ?_) I
    rintro rfl
    exact hk hk'
end w722610

theorem w816265.w470771 (W : w816265) (x : w142571 v642603) :
    W.v644959 x = w142571.v078602 Finset.univ fun c : W.s => (x.v003468 c).v563462 (W.w c) := by
  funext t
  simp only [w816265.v644959, w142571.v078602, Finset.univ_eq_attach]
  split_ifs
  · exact (Finset.sup_attach W.s fun c => w142571.v563462 (W.w c) (w142571.v003468 c x) t).symm
  · exact (Finset.inf_attach W.s fun c => w142571.v563462 (W.w c) (w142571.v003468 c x) t).symm

end w357961
