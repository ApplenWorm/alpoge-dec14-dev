module

public import P.M81685

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace w357961.w658596
open w919496 w694147

structure v024065 (w : ℝ → ℝ) : Prop where
  lim : Tendsto w atTop (𝓝 0)
  int : ∃ r, IntegrableOn (fun a => a * w a) (Ioi r)

theorem v024065.v665726 : v024065 fun _ => 0 := ⟨tendsto_const_nhds, 0, by simp⟩

theorem v024065.add {u w : ℝ → ℝ} (hu : v024065 u) (hw : v024065 w) : v024065 fun a => u a + w a := by
  obtain ⟨r, hr⟩ := hu.int
  obtain ⟨r', hr'⟩ := hw.int
  refine ⟨by simpa using hu.lim.add hw.lim, max r r', ?_⟩
  simp only [mul_add]
  exact (hr.mono_set (Ioi_subset_Ioi (le_max_left r r'))).add
    (hr'.mono_set (Ioi_subset_Ioi (le_max_right r r')))

theorem v024065.v305283 {w : ℝ → ℝ} (hw : v024065 w) (C : ℝ) : v024065 fun a => C * w a := by
  obtain ⟨r, hr⟩ := hw.int
  exact ⟨by simpa using hw.lim.const_mul C, r, by simp only [mul_left_comm]; exact hr.const_mul C⟩

theorem v024065.v964276 {w : ℝ → ℝ} (hw : v024065 w) {k : ℝ} (hk : 0 < k) : v024065 fun a => w (a / k) := by
  obtain ⟨r, hr⟩ := hw.int
  refine ⟨hw.lim.comp (tendsto_id.atTop_div_const hk), r * k, ?_⟩
  have h := (integrableOn_Ioi_comp_mul_right_iff (fun t => t * w t) (r * k) (inv_pos.2 hk)).2
    (by rwa [mul_inv_cancel_right₀ hk.ne'])
  refine IntegrableOn.congr_fun (h.const_mul k) (fun a _ => ?_) measurableSet_Ioi
  field_simp

theorem v024065.w246944 {v w : ℝ → ℝ} (hw : v024065 w) (anti : Antitone v)
    (nonneg : ∀ a, 0 ≤ v a) (le : ∀ᶠ a in atTop, v a ≤ w a) :
    IntegrableOn (fun a => a * v a) (Ioi 0) := by
  obtain ⟨r, hr⟩ := hw.int
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 le
  obtain ⟨R, hrR, w791282, hR⟩ : ∃ R, r ≤ R ∧ R₀ ≤ R ∧ 0 ≤ R := ⟨max r (max R₀ 0), by simp⟩
  rw [← Ioc_union_Ioi_eq_Ioi hR]
  refine IntegrableOn.union (IntegrableOn.mono_set ?_ Ioc_subset_Icc_self) ?_
  · exact (anti.locallyIntegrable.integrableOn_isCompact isCompact_Icc).continuousOn_mul
      continuousOn_id isCompact_Icc
  refine Integrable.mono' (hr.mono_set (Ioi_subset_Ioi hrR))
    (measurable_id.mul anti.measurable).aestronglyMeasurable.restrict
    (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
  have ha0 : 0 ≤ a := hR.trans ha.le
  rw [Real.norm_of_nonneg (mul_nonneg ha0 (nonneg a))]
  exact mul_le_mul_of_nonneg_left (hR₀ a (w791282.trans ha.le)) ha0

variable {L : Type*} [w694147 L]

theorem v517850 (v : ℝ → ℝ) :
    IntegrableOn (fun a => a * v a) (Iio 0) ↔ IntegrableOn (fun a => a * v (-a)) (Ioi 0) := by
  have e := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun a => a * v a) (s := Iio 0)
  rw [show Neg.neg ⁻¹' Iio (0 : ℝ) = Ioi 0 by ext; simp] at e
  simpa [Function.comp_def, neg_mul, IntegrableOn] using e.symm

theorem w059304 (x : w560912 L) : v024065 fun a => val (x.step a) :=
  ⟨by simpa [x.bot, w694147.val_bot] using w694147.w630051 x.anti, 0, x.w143785⟩

theorem w744117 (x : w560912 L) : v024065 fun a => v296260 L - val (x.step (-a)) := by
  have h := (w694147.w446637 fun a b h => x.anti (neg_le_neg h)).const_sub (v296260 L)
  rw [neg_surjective.iSup_comp x.step, x.top] at h
  exact ⟨by simpa [v296260] using h, 0,
    (v517850 fun a => v296260 L - val (x.step a)).1 x.w394606⟩

def w644786 (s : ℝ → L) : Prop := ∀ a, ⨅ b ∈ Iio a, s b ≤ s a

theorem w889454 {s : ℝ → L} (anti : Antitone s) (left : w644786 s) {u w : ℝ → ℝ}
    (hu : v024065 u) (hw : v024065 w) (hi : ∀ᶠ a in atTop, val (s a) ≤ u a)
    (lo : ∀ᶠ a in atTop, v296260 L - val (s (-a)) ≤ w a) : w023178 s := by
  refine ⟨anti, fun a => le_antisymm (le_iInf₂ fun b hb => anti (le_of_lt hb)) (left a), ?_, ?_,
    hu.w246944 (fun a b h => w472769 (anti h)) (fun a => w919790 _) hi, ?_⟩
  · refine w614521 (le_of_tendsto (f := fun a => v296260 L - w a)
      (by simpa using hw.lim.const_sub (v296260 L)) (lo.mono fun a h => ?_))
    linarith [w472769 (le_iSup s (-a))]
  · exact w974805 (ge_of_tendsto hu.lim (hi.mono fun a h => (w472769 (iInf_le s a)).trans h))
  · exact (v517850 fun a => v296260 L - val (s a)).2
      (hw.w246944 (fun a b h => sub_le_sub_left (w472769 (anti (neg_le_neg h))) _)
        (fun a => sub_nonneg.2 (w021539 _)) lo)

theorem w789849 {s : ℝ → L} (anti : Antitone s) (left : w644786 s) (x y : w560912 L) {k : ℝ}
    (hk : 0 < k) (hi : ∀ᶠ a in atTop, s a ≤ x.step (a / k))
    (lo : ∀ᶠ a in atTop, y.step (-(a / k)) ≤ s (-a)) : w023178 s :=
  w889454 anti left ((w059304 x).v964276 hk) ((w744117 y).v964276 hk)
    (hi.mono fun _ h => w472769 h) (lo.mono fun _ h => sub_le_sub_left (w472769 h) _)

theorem w781788 {s : ℝ → L} (anti : Antitone s) (left : w644786 s)
    (hi : ∀ᶠ a in atTop, s a = ⊥) (lo : ∀ᶠ a in atTop, s (-a) = ⊤) : w023178 s :=
  w889454 anti left v024065.v665726 v024065.v665726 (hi.mono fun _ h => by simp [h, w694147.val_bot])
    (lo.mono fun _ h => by simp [h, v296260])

theorem w319565 {s : ℝ → L} (h : ∀ a, ∀ᶠ b in 𝓝[<] a, s b ≤ s a) : w644786 s := by
  intro a
  obtain ⟨b, hb, hb'⟩ := ((h a).and eventually_mem_nhdsWithin).exists
  exact (iInf₂_le b hb').trans hb

theorem w991731 (a c : ℝ) : ∀ᶠ b in 𝓝[<] a, b ≤ c ↔ a ≤ c := by
  rcases le_or_gt a c with h | h
  · exact eventually_mem_nhdsWithin.mono fun b hb => iff_of_true ((le_of_lt hb).trans h) h
  · exact Eventually.mono (Ioo_mem_nhdsLT h) fun b hb =>
      iff_of_false (not_le.2 hb.1) (not_le.2 h)

theorem w817567 (x : w560912 L) {S : L} {a : ℝ} (h : ∀ b < a, S ≤ x.step b) : S ≤ x.step a := by
  rw [x.left a]
  exact le_iInf₂ h

theorem w713717 (x : w560912 L) (a : ℝ) : Directed (· ≥ ·) fun b : Iio a => x.step b :=
  fun i j => ⟨⟨max (i : ℝ) j, max_lt i.2 j.2⟩, x.anti (le_max_left _ _), x.anti (le_max_right _ _)⟩

theorem w526747 (x : w560912 L) (a : ℝ) : x.step a = ⨅ b : Iio a, x.step b := by
  rw [x.left a, iInf_subtype']

theorem w740773 (x : w560912 L) {g : ℝ → ℝ} (mono : Monotone g)
    (left : ∀ a, ∀ b < g a, ∃ c < a, b ≤ g c) {k : ℝ} (hk : 0 < k)
    (hi : ∀ᶠ a in atTop, a / k ≤ g a) (lo : ∀ᶠ a in atTop, g (-a) ≤ -(a / k)) :
    w023178 fun a => x.step (g a) := by
  refine w789849 (fun a b h => x.anti (mono h)) (fun a => w817567 x fun b hb => ?_) x x hk
    (hi.mono fun _ h => x.anti h) (lo.mono fun _ h => x.anti h)
  obtain ⟨c, hc, hbc⟩ := left a b hb
  exact (iInf₂_le c hc).trans (x.anti hbc)

end w357961.w658596
