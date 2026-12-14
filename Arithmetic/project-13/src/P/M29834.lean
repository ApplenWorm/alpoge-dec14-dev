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
  obtain ⟨t, ht⟩ := hw.int
  refine ⟨by simpa using hu.lim.add hw.lim, max r t, ?_⟩
  simp only [mul_add]
  exact (hr.mono_set (Ioi_subset_Ioi (le_max_left r t))).add (ht.mono_set (Ioi_subset_Ioi (le_max_right r t)))

theorem v024065.v305283 {w : ℝ → ℝ} (hw : v024065 w) (C : ℝ) : v024065 fun a => C * w a := by
  obtain ⟨r, hr⟩ := hw.int
  refine ⟨by simpa using hw.lim.const_mul C, r, ?_⟩
  simp only [mul_left_comm _ C]
  exact hr.const_mul C

theorem v024065.v964276 {w : ℝ → ℝ} (hw : v024065 w) {k : ℝ} (hk : 0 < k) : v024065 fun a => w (a / k) := by
  obtain ⟨r, hr⟩ := hw.int
  refine ⟨hw.lim.comp (tendsto_id.atTop_div_const hk), r * k, ?_⟩
  have h := (integrableOn_Ioi_comp_mul_right_iff (fun a => a * w a) (r * k) (inv_pos.2 hk)).2
    (by rwa [mul_inv_cancel_right₀ hk.ne'])
  refine IntegrableOn.congr_fun (h.const_mul k) (fun a _ => ?_) measurableSet_Ioi
  simp only [div_eq_mul_inv]
  field_simp

theorem v024065.w246944 {v w : ℝ → ℝ} (hw : v024065 w) (anti : Antitone v) (nonneg : ∀ a, 0 ≤ v a)
    (le : ∀ᶠ a in atTop, v a ≤ w a) : IntegrableOn (fun a => a * v a) (Ioi 0) := by
  obtain ⟨r, hr⟩ := hw.int
  obtain ⟨t, ht⟩ := eventually_atTop.1 le
  set R := max 0 (max r t)
  have hR : 0 ≤ R := le_max_left _ _
  have hrR : r ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have w733085 : t ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have w305471 : IntegrableOn (fun a => a * v a) (Icc 0 R) :=
    ((anti.antitoneOn _).integrableOn_isCompact isCompact_Icc).continuousOn_mul continuousOn_id isCompact_Icc
  have w278090 : IntegrableOn (fun a => a * v a) (Ioi R) := by
    refine Integrable.mono' (hr.mono_set (Ioi_subset_Ioi hrR))
      (measurable_id.mul anti.measurable).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
    have ha₀ : 0 ≤ a := hR.trans (le_of_lt ha)
    rw [Real.norm_of_nonneg (mul_nonneg ha₀ (nonneg a))]
    exact mul_le_mul_of_nonneg_left (ht a (w733085.trans (le_of_lt ha))) ha₀
  refine (w305471.union w278090).mono_set fun a ha => ?_
  rcases le_or_gt a R with h | h
  · exact Or.inl ⟨le_of_lt ha, h⟩
  · exact Or.inr h

variable {L : Type*} [w694147 L]

theorem v517850 (v : ℝ → ℝ) :
    IntegrableOn (fun a => a * v a) (Iio 0) ↔ IntegrableOn (fun a => a * v (-a)) (Ioi 0) := by
  constructor
  · intro h
    rw [← neg_zero] at h
    simpa using h.comp_neg_Ioi.neg
  · intro h
    rw [← neg_zero] at h
    simpa using h.comp_neg_Iio.neg

theorem w059304 (x : w560912 L) : v024065 fun a => val (x.step a) := by
  refine ⟨?_, 0, x.w143785⟩
  have := w630051 x.anti
  rwa [x.bot, val_bot] at this

theorem w744117 (x : w560912 L) : v024065 fun a => v296260 L - val (x.step (-a)) := by
  refine ⟨?_, 0, (v517850 _).1 x.w394606⟩
  have mono : Monotone fun a => x.step (-a) := fun a b h => x.anti (neg_le_neg h)
  have top : ⨆ a, x.step (-a) = ⊤ := by rw [← x.top]; exact neg_surjective.iSup_comp x.step
  have := (w446637 mono).const_sub (v296260 L)
  rwa [top, v296260, sub_self] at this

def w644786 (s : ℝ → L) : Prop := ∀ a, ⨅ b ∈ Iio a, s b ≤ s a

theorem w889454 {s : ℝ → L} (anti : Antitone s) (left : w644786 s) {u w : ℝ → ℝ} (hu : v024065 u)
    (hw : v024065 w) (hi : ∀ᶠ a in atTop, val (s a) ≤ u a) (lo : ∀ᶠ a in atTop, v296260 L - val (s (-a)) ≤ w a) :
    w023178 s where
  anti := anti
  left a := le_antisymm (le_iInf₂ fun _ hb => anti (le_of_lt hb)) (left a)
  top := by
    refine w614521 (sub_nonpos.1 (ge_of_tendsto hw.lim (lo.mono fun a ha => le_trans ?_ ha)))
    exact sub_le_sub_left (w472769 (le_iSup s (-a))) _
  bot := w974805 (ge_of_tendsto hu.lim (hi.mono fun a ha => (w472769 (iInf_le s a)).trans ha))
  w143785 := hu.w246944 (fun _ _ h => w472769 (anti h)) (fun _ => w919790 _) hi
  w394606 := (v517850 fun a => v296260 L - val (s a)).2 <|
    hw.w246944 (fun _ _ h => sub_le_sub_left (w472769 (anti (neg_le_neg h))) _)
      (fun _ => sub_nonneg.2 (w021539 _)) lo

theorem w789849 {s : ℝ → L} (anti : Antitone s) (left : w644786 s) (x y : w560912 L) {k : ℝ} (hk : 0 < k)
    (hi : ∀ᶠ a in atTop, s a ≤ x.step (a / k)) (lo : ∀ᶠ a in atTop, y.step (-(a / k)) ≤ s (-a)) : w023178 s :=
  w889454 anti left ((w059304 x).v964276 hk) ((w744117 y).v964276 hk) (hi.mono fun _ h => w472769 h)
    (lo.mono fun _ h => sub_le_sub_left (w472769 h) _)

theorem w781788 {s : ℝ → L} (anti : Antitone s) (left : w644786 s)
    (hi : ∀ᶠ a in atTop, s a = ⊥) (lo : ∀ᶠ a in atTop, s (-a) = ⊤) : w023178 s :=
  w889454 anti left .v665726 .v665726 (hi.mono fun _ h => by rw [h, val_bot])
    (lo.mono fun _ h => by rw [h, v296260, sub_self])

theorem w319565 {s : ℝ → L} (h : ∀ a, ∀ᶠ b in 𝓝[<] a, s b ≤ s a) : w644786 s := fun a => by
  obtain ⟨b, hb, hba⟩ := ((h a).and self_mem_nhdsWithin).exists
  exact iInf₂_le_of_le b hba hb

theorem w991731 (a c : ℝ) : ∀ᶠ b in 𝓝[<] a, b ≤ c ↔ a ≤ c := by
  rcases le_or_gt a c with h | h
  · filter_upwards [self_mem_nhdsWithin] with b hb
    exact iff_of_true ((le_of_lt hb).trans h) h
  · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h)] with b hb
    exact iff_of_false (not_le.2 hb) h.not_ge

theorem w817567 (x : w560912 L) {S : L} {a : ℝ} (h : ∀ b < a, S ≤ x.step b) : S ≤ x.step a := by
  rw [x.left a]
  exact le_iInf₂ h

theorem w713717 (x : w560912 L) (a : ℝ) : Directed (· ≥ ·) fun b : Iio a => x.step b :=
  Antitone.directed_ge fun _ _ h => x.anti h

theorem w526747 (x : w560912 L) (a : ℝ) : x.step a = ⨅ b : Iio a, x.step b := by
  rw [x.left a, iInf_subtype']

theorem w740773 (x : w560912 L) {g : ℝ → ℝ} (mono : Monotone g) (left : ∀ a, ∀ b < g a, ∃ c < a, b ≤ g c)
    {k : ℝ} (hk : 0 < k) (hi : ∀ᶠ a in atTop, a / k ≤ g a) (lo : ∀ᶠ a in atTop, g (-a) ≤ -(a / k)) :
    w023178 fun a => x.step (g a) := by
  refine w789849 (x.anti.comp_monotone mono) (fun a => w817567 x fun b hb => ?_) x x hk
    (hi.mono fun _ h => x.anti h) (lo.mono fun _ h => x.anti h)
  obtain ⟨c, hc, hbc⟩ := left a b hb
  exact iInf₂_le_of_le c hc (x.anti hbc)

end w357961.w658596
