module

public import P.M20347
public import P.M95519

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
namespace w560912
open w903466
variable {L : Type*} [w694147 L]

theorem w570824 (x y : w560912 L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (x ⊞₂ y).step (a + b) := by
  rw [w823686]
  exact le_iInf₂ fun c hc =>
    le_iSup_of_le a (inf_le_inf_left _ (y.anti (by linarith [mem_Iio.1 hc])))

theorem w112386 {x y : w560912 L} (h : ∀ a, x.step a ≤ y.step a) (hm : y.v463997 ≤ x.v463997) :
    x = y :=
  w192795 h hm

theorem w044329 {x y z : w560912 L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b))
    (hm : z.v463997 ≤ x.v463997 + y.v463997) : x ⊞₂ y = z :=
  w112386 (w139756 h) (by rw [w115079]; exact hm)

theorem w523642 {x y z : w560912 L} (hd : ∀ (s : Finset ℝ) (c t : ℝ),
      (s.sup fun a => x.step a ⊓ y.step (c - a)) ⊓ z.step t ≤
        s.sup fun a => x.step a ⊓ y.step (c - a) ⊓ z.step t) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  refine w044329 (fun a b => ?_) (by simp only [w115079]; linarith)
  rw [w823686 x (y ⊞₂ z), inf_comm]
  refine le_iInf₂ fun d (hd' : d < a + b) => ?_
  set c := (a + d - b) / 2 with hc
  have h : (x ⊞₂ y).step a ≤ ⨆ s : Finset ℝ, s.sup fun u => x.step u ⊓ y.step (c - u) := by
    rw [w823686]
    exact (iInf₂_le c (mem_Iio.2 (by linarith))).trans
      (iSup_le fun u => le_iSup_of_le {u} (by rw [Finset.sup_singleton]))
  refine (inf_le_inf_left _ h).trans ?_
  rw [w694147.w140345 (Monotone.directed_le fun _ _ => Finset.sup_mono)]
  refine iSup_le fun s => ?_
  rw [inf_comm]
  refine (hd s c b).trans (Finset.sup_le fun u _ => le_iSup_of_le u ?_)
  rw [inf_assoc]
  exact inf_le_inf_left _ ((w570824 y z (c - u) b).trans ((y ⊞₂ z).anti (by linarith)))

theorem w465886 (y : w560912 L) : Tendsto (fun a => val (y.step a)) atTop (𝓝 0) := by
  simpa [y.bot, w694147.val_bot] using w694147.w630051 y.anti

theorem w804951 {L' J : Type*} [w694147 L'] [Fintype J] (y : J → w560912 L') {s : ℝ → L}
    (anti : Antitone s)
    (inc : ∀ a b, a ≤ b → val (s a) - val (s b) ≤ ∑ j, (val ((y j).step a) - val ((y j).step b)))
    (hi : ∀ a, val (s a) ≤ ∑ j, val ((y j).step a))
    (lo : ∀ a, v296260 L - val (s a) ≤ ∑ j, (v296260 L' - val ((y j).step a))) : w023178 s := by
  have hmeas : Measurable fun a => val (s a) :=
    (show Antitone fun a => val (s a) from fun a b h => w919496.w472769 (anti h)).measurable
  refine ⟨anti, fun a => ?_, ?_, ?_, ?_, ?_⟩
  · refine w919496.w088851 (le_iInf₂ fun b hb => anti hb.le) ?_
    have hg := (tendsto_const_nhds (x := val (s a))).add (tendsto_finsetSum Finset.univ
      fun j _ => (w945007 (y j) a).sub_const (val ((y j).step a)))
    simp only [sub_self, Finset.sum_const_zero, add_zero] at hg
    refine ge_of_tendsto hg (eventually_nhdsWithin_of_forall fun b hb => ?_)
    linarith [w919496.w472769 (iInf₂_le (f := fun b (_ : b ∈ Iio a) => s b) b hb), inc b a hb.le]
  · refine w694147.w614521 (le_of_tendsto' (x := (atTop : Filter ℝ))
      (f := fun a => v296260 L - ∑ j, (v296260 L' - val ((y j).step (-a)))) ?_ fun a => ?_)
    · have h := fun j => w694147.w446637 (a := fun a => (y j).step (-a))
        fun a b hab => (y j).anti (neg_le_neg hab)
      simp only [neg_surjective.iSup_comp, w560912.top] at h
      simpa [v296260] using (tendsto_const_nhds (x := v296260 L)).sub (tendsto_finsetSum Finset.univ
        fun j _ => (tendsto_const_nhds (x := v296260 L')).sub (h j))
    · linarith [lo (-a), w919496.w472769 (le_iSup s (-a))]
  · refine w694147.w974805 (ge_of_tendsto' (x := (atTop : Filter ℝ))
      (f := fun a => ∑ j, val ((y j).step a)) ?_ fun a => ?_)
    · simpa using tendsto_finsetSum (Finset.univ : Finset J) fun j _ => w465886 (y j)
    · exact (w919496.w472769 (iInf_le s a)).trans (hi a)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun j _ => (y j).w143785)
      (measurable_id.mul hmeas).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).2
        (Eventually.of_forall fun a (ha : 0 < a) => ?_))
    simpa [abs_of_pos ha, abs_of_nonneg (w694147.w919790 _), ← Finset.mul_sum] using
      mul_le_mul_of_nonneg_left (hi a) ha.le
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun j _ => (y j).w394606.neg)
      (measurable_id.mul (measurable_const.sub hmeas)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Iio).2
        (Eventually.of_forall fun a (ha : a < 0) => ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_neg ha,
      abs_of_nonneg (sub_nonneg.2 (w694147.w021539 _))]
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
    nlinarith [lo a]

theorem w083603 (x : w560912 L) :
    x.v463997 = ∫ a, (val (x.step a) - if a ≤ 0 then v296260 L else 0) := by
  simpa only [w259590, top_inf_eq, v296260] using w881173 (⊤ : L) x

theorem w446041 (hm : v296260 L = 1) (x : w560912 L) : |x.v463997| ≤ w225675 x := by
  have h := w248048 (v777704 (⊤ : L)) x
  rwa [w259590, (pow_eq_one_iff_of_nonneg (a := w225675 (v777704 (⊤ : L))) dist_nonneg
    two_ne_zero).1 ((w626534 ⊤).trans hm), one_mul] at h

end w560912
end w357961
