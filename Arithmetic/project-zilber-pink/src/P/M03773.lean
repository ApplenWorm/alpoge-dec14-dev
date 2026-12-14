module

public import P.M71103
public import P.M50206

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w560912.w047084
open w903466
variable {L : Type*} [w694147 L]

private def v036057 (s a : ℝ) : ℝ := (if a ≤ s then 1 else 0) - if a ≤ 0 then 1 else 0

private theorem w705388 (s : ℝ) :
    (v036057 s = fun a => (Ioc 0 s).indicator 1 a - (Ioc s 0).indicator 1 a) ∧
      ∀ a, |v036057 s a| = (Ioc 0 s).indicator 1 a + (Ioc s 0).indicator 1 a := by
  refine ⟨funext fun a => ?_, fun a => ?_⟩ <;>
    simp only [v036057, indicator_apply, mem_Ioc, Pi.one_apply] <;>
    rcases le_or_gt a 0 with h | h <;> rcases le_or_gt a s with h' | h' <;>
    simp [h, h', not_lt.2, not_le.2]

private theorem w146848 (a b : ℝ) : Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) :=
  (integrable_indicator_iff measurableSet_Ioc).2 <| integrableOn_const measure_Ioc_lt_top.ne

private theorem w743129 (a b : ℝ) :
    ∫ t, (Ioc a b).indicator (1 : ℝ → ℝ) t = max (b - a) 0 := by
  rw [integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc]

private theorem w350915 (s : ℝ) : Integrable (v036057 s) := by
  rw [(w705388 s).1]; exact (w146848 _ _).sub (w146848 _ _)

private theorem w314542 (s : ℝ) : ∫ a, v036057 s a = s := by
  rw [(w705388 s).1, integral_sub (w146848 _ _) (w146848 _ _), w743129,
    w743129, sub_zero, zero_sub, max_zero_sub_max_neg_zero_eq_self]

private theorem w738952 (s : ℝ) : ∫ a, |v036057 s a| = |s| := by
  simp only [(w705388 s).2]
  rw [integral_add (w146848 _ _) (w146848 _ _), w743129, w743129, sub_zero,
    zero_sub, max_zero_add_max_neg_zero_eq_abs_self]

private theorem w277475 (x y : w560912 L) :
    Integrable (fun q : (ℝ × ℝ) × ℝ => v036057 q.1.1 q.2 * q.1.2) ((w663959 x y).prod volume) := by
  have hm : Measurable fun q : (ℝ × ℝ) × ℝ => v036057 q.1.1 q.2 * q.1.2 :=
    ((Measurable.ite (measurableSet_le measurable_snd measurable_fst.fst) measurable_const
      measurable_const).sub (Measurable.ite (measurableSet_le measurable_snd measurable_const)
      measurable_const measurable_const)).mul measurable_fst.snd
  refine (integrable_prod_iff hm.aestronglyMeasurable).2
    ⟨ae_of_all _ fun p => (w350915 p.1).mul_const p.2, ?_⟩
  refine (w074202 x y).abs.congr (ae_of_all _ fun p => ?_)
  simp only [norm_mul, Real.norm_eq_abs, integral_mul_const, w738952, abs_mul]

private theorem w371685 (x y : w560912 L) (a : ℝ) :
    w530770 (v777704 (x.step a)) y - (if a ≤ 0 then y.v463997 else 0) = ∫ p, v036057 p.1 a * p.2 ∂w663959 x y := by
  have h1 : Integrable (fun p : ℝ × ℝ => if a ≤ p.1 then p.2 else 0) (w663959 x y) := by
    refine ((w495244 x y).indicator
      (measurableSet_le (measurable_const (a := a)) measurable_fst)).congr
      (ae_of_all _ fun p => ?_)
    simp only [indicator_apply, mem_ofPred_eq]
  have h2 : Integrable (fun p : ℝ × ℝ => if a ≤ 0 then p.2 else 0) (w663959 x y) := by
    split_ifs
    exacts [w495244 x y, integrable_zero _ _ _]
  have : ∀ p : ℝ × ℝ,
      v036057 p.1 a * p.2 = (if a ≤ p.1 then p.2 else 0) - if a ≤ 0 then p.2 else 0 := by
    intro p; unfold v036057; split_ifs <;> ring
  rw [integral_congr_ae (ae_of_all _ this), integral_sub h1 h2, w315221, w734201 x y]
  split_ifs <;> simp

theorem w527455 (x y : w560912 L) :
    Integrable fun a => w530770 (v777704 (x.step a)) y - if a ≤ 0 then y.v463997 else 0 :=
  (w277475 x y).integral_prod_right.congr (ae_of_all _ fun a => (w371685 x y a).symm)

theorem w447700 (x y : w560912 L) :
    w530770 x y = ∫ a, (w530770 (v777704 (x.step a)) y - if a ≤ 0 then y.v463997 else 0) := by
  calc w530770 x y = ∫ p, p.1 * p.2 ∂w663959 x y := w360990 x y
    _ = ∫ p, (∫ a, v036057 p.1 a * p.2) ∂w663959 x y := by
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        simp only [integral_mul_const, w314542]
    _ = ∫ a, ∫ p, v036057 p.1 a * p.2 ∂w663959 x y := integral_integral_swap (w277475 x y)
    _ = _ := integral_congr_ae (ae_of_all _ fun a => (w371685 x y a).symm)

theorem w164374 (S : L) (x : w560912 L) :
    Integrable fun a => val (S ⊓ x.step a) - if a ≤ 0 then val S else 0 := by
  simpa only [w229852, w489059, inf_comm] using w527455 x (v777704 S)

theorem w881173 (S : L) (x : w560912 L) :
    w530770 (v777704 S) x = ∫ a, (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) := by
  rw [w044525, w447700]
  simp only [w229852, w489059, inf_comm]

theorem w403311 (S T : L) : dist (v777704 S) (v777704 T) ^ 2 = w919496.v560712 S T := by
  have h := w229852 S T
  simp only [w903466.w530770] at h
  rw [w919496.w080976]
  linarith [w626534 S, w626534 T]

private theorem w760808 (x : w560912 L) (a : ℝ) {u : ℝ} (hu : val (x.step a) < u) :
    ∃ b < a, val (x.step b) < u := by
  obtain ⟨c, hc, hlim⟩ := w919496.down (fun n : ℕ => x.step (a - 1 / ((n : ℝ) + 1)))
    (fun m n h => x.anti (by gcongr)) ⟨0, by rintro _ ⟨n, rfl⟩; exact w919790 _⟩
  have hca : c ≤ x.step a := by
    rw [x.left a]
    refine le_iInf₂ fun b hb => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (mem_Iio.1 hb))
    exact (hc n).trans (x.anti (by linarith))
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds ((w472769 hca).trans_lt hu))).exists
  exact ⟨_, by simp only [sub_lt_self_iff]; positivity, hn⟩

theorem w945007 (x : w560912 L) (a : ℝ) :
    Tendsto (fun b => val (x.step b)) (𝓝[<] a) (𝓝 (val (x.step a))) := by
  refine tendsto_order.2 ⟨fun u hu => eventually_nhdsWithin_of_forall fun b hb =>
    hu.trans_le (w472769 (x.anti (le_of_lt hb))), fun u hu => ?_⟩
  obtain ⟨b, hb, hbu⟩ := w760808 x a hu
  filter_upwards [Ioo_mem_nhdsLT hb] with c hc using (w472769 (x.anti hc.1.le)).trans_lt hbu

theorem w646039 (x : w560912 L) (a : ℝ) :
    Tendsto (fun b => v777704 (x.step b)) (𝓝[<] a) (𝓝 (v777704 (x.step a))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h := ((w945007 x a).sub_const (val (x.step a))).sqrt
  rw [sub_self, Real.sqrt_zero] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun b hb => ?_)
  have hle : x.step a ≤ x.step b := x.anti hb.le
  dsimp only
  rw [← Real.sqrt_sq (dist_nonneg (x := v777704 (x.step b))), w403311, w919496.v560712,
    sup_eq_left.2 hle, inf_eq_right.2 hle]

theorem w937969 (x y : w560912 L) (a : ℝ) :
    Tendsto (fun b => w530770 (v777704 (x.step b)) y) (𝓝[<] a) (𝓝 (w530770 (v777704 (x.step a)) y)) := by
  have h := w646039 x a
  simp only [w903466.w530770, w903466.w225675]
  exact ((((h.dist tendsto_const_nhds).pow 2).add tendsto_const_nhds).sub
    ((h.dist tendsto_const_nhds).pow 2)).div_const 2

theorem w351559 (S : L) (x : w560912 L) (a : ℝ) :
    Tendsto (fun b => val (S ⊓ x.step b)) (𝓝[<] a) (𝓝 (val (S ⊓ x.step a))) := by
  simpa only [w229852, inf_comm] using w937969 x (v777704 S) a

theorem w432727 {f g : ℝ → ℝ} {a u v : ℝ} (ae : ∀ᵐ b, b < a → f b ≤ g b)
    (hf : Tendsto f (𝓝[<] a) (𝓝 u)) (hg : Tendsto g (𝓝[<] a) (𝓝 v)) : u ≤ v := by
  by_contra! h
  obtain ⟨m, hvm, w952903⟩ := exists_between h
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
    ((hg.eventually (gt_mem_nhds hvm)).and (hf.eventually (lt_mem_nhds w952903)))
  have := ae_restrict_neBot.2 (by simp [Real.volume_Ioo, mem_Iio.1 hl] : volume (Ioo l a) ≠ 0)
  obtain ⟨b, hb, hfg⟩ := ((ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := l) (b := a))).and
    (ae_restrict_of_ae ae)).exists
  exact ((hsub hb).1.trans (hsub hb).2).not_ge (hfg hb.2)

theorem w304750 {f g : ℝ → ℝ} (ae : f =ᵐ[volume] g) {a : ℝ}
    (hf : Tendsto f (𝓝[<] a) (𝓝 (f a))) (hg : Tendsto g (𝓝[<] a) (𝓝 (g a))) : f a = g a :=
  le_antisymm (w432727 (ae.mono fun _ h _ => h.le) hf hg)
    (w432727 (ae.mono fun _ h _ => h.ge) hg hf)

theorem w852331 {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (le : ∀ᵐ a, f a ≤ g a)
    (h : ∫ a, g a ≤ ∫ a, f a) : f =ᵐ[volume] g :=
  (integral_eq_iff_of_ae_le hf hg le).1 (le_antisymm (integral_mono_ae hf hg le) h)

theorem w581256 {deg : L → ℝ} {x : w560912 L}
    (int : Integrable fun a => deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) :
    w615686 deg x = ∫ a, (deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) := by
  rw [w615686, ← integral_add_compl measurableSet_Ioi int, compl_Ioi]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun a ha => by simp [not_le.2 (mem_Ioi.1 ha)]
  · exact setIntegral_congr_fun measurableSet_Iic fun a ha => by simp [mem_Iic.1 ha]

theorem w259590 (x : w560912 L) : w530770 (v777704 ⊤) x = x.v463997 := by
  rw [w226703, w120078, one_mul]

theorem w911232 (z x : w560912 L) : w530770 z x = w615686 (fun S => w530770 (v777704 S) x) z := by
  have h := w581256 (deg := fun S => w530770 (v777704 S) x) (x := z)
    (by simpa only [w259590] using w527455 z x)
  simp only [w259590] at h
  rw [h, w447700]

end w357961.w560912.w047084
