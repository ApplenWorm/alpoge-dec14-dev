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
  exact le_iInf₂ fun c hc => le_iSup_of_le a (inf_le_inf_left _ (y.anti (by linarith [mem_Iio.1 hc])))

theorem w112386 {x y : w560912 L} (h : ∀ a, x.step a ≤ y.step a) (hm : y.v463997 ≤ x.v463997) : x = y := by
  ext a
  exact w919496.w088851 (h a) (by rw [← w212221, ← w212221, w440898 h hm])

theorem w044329 {x y z : w560912 L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b))
    (hm : z.v463997 ≤ x.v463997 + y.v463997) : x ⊞₂ y = z :=
  w112386 (w139756 h) (by rwa [w115079])

theorem w523642 {x y z : w560912 L} (hd : ∀ (s : Finset ℝ) (c t : ℝ),
      (s.sup fun a => x.step a ⊓ y.step (c - a)) ⊓ z.step t ≤ s.sup fun a => x.step a ⊓ y.step (c - a) ⊓ z.step t) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  refine w044329 (fun s t => ?_) (by simp only [w115079, add_assoc, le_refl])
  rw [(x ⊞₂ (y ⊞₂ z)).left]
  refine le_iInf₂ fun c hc => ?_
  have h₁ : (x ⊞₂ y).step s ≤ ⨆ u : Finset ℝ, u.sup fun a => x.step a ⊓ y.step (c - t - a) := by
    rw [w823686]
    refine iInf₂_le_of_le (c - t) (by simpa [sub_lt_iff_lt_add] using hc) (iSup_le fun a => ?_)
    exact le_iSup_of_le {a} (by simp)
  refine (inf_le_inf_right _ h₁).trans ?_
  rw [inf_comm, w694147.w140345 (Monotone.directed_le fun u u' h => Finset.sup_mono h)]
  refine iSup_le fun u => ?_
  rw [inf_comm]
  refine (hd u _ t).trans (Finset.sup_le fun a _ => ?_)
  have h₂ := w570824 y z (c - t - a) t
  have h₃ := w570824 x (y ⊞₂ z) a (c - t - a + t)
  rw [show a + (c - t - a + t) = c by ring] at h₃
  rw [inf_assoc]
  exact (inf_le_inf_left _ h₂).trans h₃

theorem w465886 (y : w560912 L) : Tendsto (fun a => val (y.step a)) atTop (𝓝 0) := by
  have := w694147.w630051 y.anti
  rwa [y.bot, w694147.val_bot] at this

theorem w804951 {L' J : Type*} [w694147 L'] [Fintype J] (y : J → w560912 L') {s : ℝ → L} (anti : Antitone s)
    (inc : ∀ a b, a ≤ b → val (s a) - val (s b) ≤ ∑ j, (val ((y j).step a) - val ((y j).step b)))
    (hi : ∀ a, val (s a) ≤ ∑ j, val ((y j).step a))
    (lo : ∀ a, v296260 L - val (s a) ≤ ∑ j, (v296260 L' - val ((y j).step a))) : w023178 s := by
  have w573381 : Antitone fun a => val (s a) := fun a b h => w472769 (anti h)
  refine ⟨anti, fun a => ?_, ?_, ?_, ?_, ?_⟩
  · refine w919496.w088851 (le_iInf₂ fun b hb => anti (le_of_lt hb)) ?_
    have lim : Tendsto (fun b => val (s a) + ∑ j, (val ((y j).step b) - val ((y j).step a))) (𝓝[<] a)
        (𝓝 (val (s a))) := by
      simpa using (tendsto_finsetSum Finset.univ fun j _ =>
        (w945007 (y j) a).sub_const (val ((y j).step a))).const_add (val (s a))
    refine ge_of_tendsto lim ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    have := w472769 (iInf₂_le (f := fun b (_ : b ∈ Iio a) => s b) b hb)
    linarith [inc b a (le_of_lt hb)]
  · refine w694147.w614521 ?_
    have lim : Tendsto (fun n : ℕ => v296260 L - ∑ j, (v296260 L' - val ((y j).step (-n)))) atTop (𝓝 (v296260 L)) := by
      simpa using (tendsto_finsetSum Finset.univ fun j _ =>
        (w389876 (y j)).const_sub (v296260 L')).const_sub (v296260 L)
    refine le_of_tendsto' lim fun n => ?_
    have := w472769 (le_iSup s (-n))
    linarith [lo (-n)]
  · refine w694147.w974805 ?_
    have lim : Tendsto (fun a => ∑ j, val ((y j).step a)) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun j _ => w465886 (y j)
    exact ge_of_tendsto' lim fun a => (w472769 (iInf_le s a)).trans (hi a)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun j _ => (y j).w143785)
      (measurable_id.mul w573381.measurable).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
    rw [← Finset.mul_sum, Real.norm_of_nonneg (mul_nonneg (le_of_lt ha) (w919790 _))]
    exact mul_le_mul_of_nonneg_left (hi a) (le_of_lt ha)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun j _ => (y j).w394606).neg
      (measurable_id.mul (measurable_const.sub w573381.measurable)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
    rw [Pi.neg_apply, ← Finset.mul_sum,
      Real.norm_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha) (sub_nonneg.2 (w021539 _)))]
    exact neg_le_neg (mul_le_mul_of_nonpos_left (lo a) (le_of_lt ha))

theorem w083603 (x : w560912 L) : x.v463997 = ∫ a, (val (x.step a) - if a ≤ 0 then v296260 L else 0) := by
  simpa [w226703, w120078, v296260] using w881173 ⊤ x

theorem w446041 (hm : v296260 L = 1) (x : w560912 L) : |x.v463997| ≤ w225675 x := by
  have h := w248048 (v777704 (⊤ : L)) x
  have h₁ : w225675 (v777704 (⊤ : L)) = 1 :=
    (sq_eq_sq₀ (w603083 _) zero_le_one).1 (by rw [w626534, one_pow]; exact hm)
  rwa [h₁, w226703, w120078, one_mul, one_mul] at h

end w560912
end w357961
