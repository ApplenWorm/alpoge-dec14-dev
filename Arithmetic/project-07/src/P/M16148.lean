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
  isProbabilityMeasure_iff_real.2 (by rw [w650176, hm])

theorem w693782 {t : ℝ≥0} (ht : t ≠ 0) (x y : w560912 L) :
    w663959 (t • x) (t • y) = (w663959 x y).map fun z => (t : ℝ) • z :=
  w562734 _ _ fun a b => by
    have pos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), w927538 ht, w927538 ht,
      ← w076839]
    congr 1
    ext z
    simp only [mem_preimage, mem_prod, mem_Ici, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, div_le_iff₀' pos]

theorem w503308 (hm : v296260 L = 1) : w663959 (0 : w560912 L) 0 = Measure.dirac 0 :=
  w562734 _ _ fun a b => by
    rw [Measure.real, Measure.dirac_apply' _ (measurableSet_Ici.prod measurableSet_Ici), w767154, w767154]
    by_cases ha : a ≤ 0 <;> by_cases hb : b ≤ 0 <;>
      simp [indicator, ha, hb, w694147.val_bot, Prod.le_def, ← hm, v296260]
end w560912

namespace w722610
variable (P : w722610) {I : Finset v642603} {x x' : w142571 v642603}

instance (x x' : w142571 v642603) : IsProbabilityMeasure (w560912.w663959 (P.F x) (P.F x')) :=
  w560912.w904440 (L := P.M.Sub Unit) P.rep.mass _ _

theorem w509902 (hx : x.v818032) (hx' : x'.v818032) (g : w354531 v642603) :
    w560912.w663959 (P.F (x.move g.1)) (P.F (x'.move g.1)) = w560912.w663959 (P.F x) (P.F x') := by
  obtain ⟨act, w553964, step⟩ := P.rep.w677320 w982588 P.model P.gen
  refine w560912.w562734 _ _ fun a b => ?_
  rw [w560912.w076839, ← step g x a hx, ← step g x' b hx']
  exact (w553964 g Unit _).symm.trans (congrArg w322504.w553964 ((act.hom g).w102243 _ _))

theorem w961050 (hx : x.w892331 I) (hx' : x'.w892331 I) (c : ℕ) {w : ℝ} (hw : 0 < w) :
    w560912.w663959 (P.F ((x.v003468 c).v563462 w)) (P.F ((x'.v003468 c).v563462 w)) =
      (w560912.w663959 (P.F x) (P.F x')).map fun z => w • z := by
  lift w to ℝ≥0 using hw.le
  have ne : w ≠ 0 := (NNReal.coe_pos.1 hw).ne'
  obtain ⟨g, -, -, hg⟩ := w828516 c I
  rw [P.rep.w414092 w982588 P.model ⟨_, hx.v003468 c⟩ ne, P.rep.w414092 w982588 P.model ⟨_, hx'.v003468 c⟩ ne,
    w560912.w693782 ne, hg x hx, hg x' hx', P.w509902 ⟨I, hx⟩ ⟨I, hx'⟩]

theorem w297624 {I' : Finset v642603} {y y' : w142571 v642603} (hx : x.w892331 I) (hx' : x'.w892331 I) (hy : y.w892331 I')
    (hy' : y'.w892331 I') (hd : Disjoint I I') : w560912.w663959 (P.F (x.add y)) (P.F (x'.add y')) =
      ((w560912.w663959 (P.F x) (P.F x')).prod (w560912.w663959 (P.F y) (P.F y'))).map fun p => p.1 + p.2 := by
  have step : ∀ {A : Finset v642603} {z : w142571 v642603}, z.w892331 A → ∀ a,
      v747052.v968609 (w127576 w142571.v818032 P.F A) Unit ((P.F z).step a) := fun hz a => .gen ⟨_, a, ⟨_, hz⟩, hz, rfl⟩
  rw [P.add _ _ _ _ hx hy hd, P.add _ _ _ _ hx' hy' hd]
  exact w322504.Indep.w693026 (P.prod.v255836 hd) (v747052.w192405 _) (v747052.w192405 _) P.rep.mass (step hx) (step hy)
    (step hx') (step hy')

theorem w793837 (hx : x.w892331 I) (hx' : x'.w892331 I) {J : Type} [Fintype J] [DecidableEq J] {c : J → ℕ}
    (hc : Function.Injective c) {w : J → ℝ} (hw : ∀ k, 0 < w k) (s : Finset J) :
    w560912.w663959 (P.F (w142571.v078602 s fun k => (x.v003468 (c k)).v563462 (w k)))
        (P.F (w142571.v078602 s fun k => (x'.v003468 (c k)).v563462 (w k))) =
      (Measure.pi fun _ : J => w560912.w663959 (P.F x) (P.F x')).map fun ω => ∑ k ∈ s, w k • ω k := by
  have w821279 : ∀ {k k'}, k ≠ k' → Disjoint (I.image (v642603.v602423 (c k))) (I.image (v642603.v602423 (c k'))) := fun ne => by
    simp only [Finset.disjoint_left, Finset.mem_image]
    rintro _ ⟨n, -, rfl⟩ ⟨n', -, e⟩
    exact ne (hc (v642603.w613597 e).1).symm
  have on : ∀ {z : w142571 v642603}, z.w892331 I → ∀ s : Finset J, (w142571.v078602 s fun k => (z.v003468 (c k)).v563462 (w k)).w892331
      (s.biUnion fun k => I.image (v642603.v602423 (c k))) := fun hz s =>
    w142571.w534032 s _ _ (fun k _ => (hz.v003468 _).v563462 (hw k)) fun _ _ _ _ ne => w821279 ne
  induction s using Finset.induction_on with
  | empty =>
    rw [w142571.v022271, w142571.v022271, P.rep.zero,
      w560912.w503308 (L := P.M.Sub Unit) P.rep.mass]
    simp
  | insert k s hk ih =>
    rw [w142571.v801870, w142571.v801870, w176626 _ w hk, ← ih, ← P.w961050 hx hx' (c k) (hw k)]
    exact P.w297624 ((hx.v003468 _).v563462 (hw k)) ((hx'.v003468 _).v563462 (hw k)) (on hx s) (on hx' s)
      ((Finset.disjoint_biUnion_right _ _ _).2 fun k' hk' => w821279 fun e => hk (e ▸ hk'))
end w722610

theorem w816265.w470771 (W : w816265) (x : w142571 v642603) :
    W.v644959 x = w142571.v078602 Finset.univ fun c : W.s => (x.v003468 c).v563462 (W.w c) := by
  funext t
  simp only [w816265.v644959, w142571.v078602, Finset.univ_eq_attach]
  rw [Finset.sup_attach W.s fun c => (x.v003468 c).v563462 (W.w c) t,
    Finset.inf_attach W.s fun c => (x.v003468 c).v563462 (W.w c) t]

end w357961
