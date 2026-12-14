module

public import P.M65838
public import P.M88122

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
namespace w560912
open w903466 w919496
variable {L : Type*} [w694147 L] {s s' : ℝ → L} {x y : w560912 L}

structure w181190 (s : ℝ → L) : Prop where
  anti : Antitone s
  low : ∃ a, s a = ⊤
  high : ∃ a, s a = ⊥

theorem v804745.w321324 {R : ℝ} (h : v804745 x R) : w181190 x.step :=
  ⟨x.anti, ⟨-R, h.low _ le_rfl⟩, ⟨R + 1, h.high _ (by linarith)⟩⟩

theorem w408578 (h : (range x.step).Finite) : w181190 x.step :=
  (w508773 h).choose_spec.w321324

theorem w181190.w447613 (h : w181190 s) : ∃ R, 0 ≤ R ∧ (∀ a ≤ -R, s a = ⊤) ∧ ∀ a ≥ R, s a = ⊥ := by
  obtain ⟨anti, ⟨a, ha⟩, b, hb⟩ := h
  refine ⟨|a| + |b|, by positivity, fun c hc => top_unique ?_, fun c hc => bot_unique ?_⟩
  · exact ha.ge.trans (anti (by linarith [neg_abs_le a, abs_nonneg b]))
  · exact (anti (by linarith [le_abs_self b, abs_nonneg a])).trans hb.le

theorem w181190.v121055 (h : w181190 s) (c : ℝ) : w181190 fun a => s (a - c) := by
  obtain ⟨anti, ⟨a, ha⟩, b, hb⟩ := h
  exact ⟨fun u v huv => anti (by linarith), ⟨a + c, by simpa using ha⟩, b + c, by simpa using hb⟩

private theorem w181190.map₂ {f : L → L → L} (hf : ∀ {a b c d : L}, a ≤ b → c ≤ d → f a c ≤ f b d)
    (ht : f ⊤ ⊤ = ⊤) (hb : f ⊥ ⊥ = ⊥) (h : w181190 s) (h' : w181190 s') :
    w181190 fun a => f (s a) (s' a) := by
  obtain ⟨R, -, hl, hh⟩ := h.w447613
  obtain ⟨R', -, hl', hh'⟩ := h'.w447613
  refine ⟨fun a b hab => hf (h.anti hab) (h'.anti hab), ⟨-max R R', ?_⟩, max R R', ?_⟩
  · rw [hl _ (by simp), hl' _ (by simp), ht]
  · rw [hh _ (by simp), hh' _ (by simp), hb]

theorem w181190.v467638 (h : w181190 s) (h' : w181190 s') : w181190 fun a => s a ⊓ s' a :=
  h.map₂ inf_le_inf (by simp) (by simp) h'

theorem w181190.v479243 (h : w181190 s) (h' : w181190 s') : w181190 fun a => s a ⊔ s' a :=
  h.map₂ sup_le_sup (by simp) (by simp) h'

def w499190 (s : ℝ → L) (a : ℝ) : ℝ := val (s a) - if a < 0 then v296260 L else 0

private theorem w782066 {R : ℝ} (hR : 0 ≤ R) (hl : ∀ a ≤ -R, s a = ⊤) (hh : ∀ a ≥ R, s a = ⊥)
    {a : ℝ} (ha : a ∉ Icc (-R) R) : w499190 s a = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at ha
  rcases ha with ha | ha
  · simp [w499190, hl a ha.le, show a < 0 by linarith, v296260]
  · simp [w499190, hh a ha.le, w694147.val_bot, show ¬a < 0 by linarith]

private theorem w425643 (h : Antitone s) : Antitone fun a => val (s a) :=
  fun _ _ hab => w472769 (h hab)

theorem w181190.w306626 (h : w181190 s) : Integrable (w499190 s) := by
  obtain ⟨R, hR, hl, hh⟩ := h.w447613
  have hm : Measurable (w499190 s) :=
    (w425643 h.anti).measurable.sub
      (Measurable.ite measurableSet_Iio measurable_const measurable_const)
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := Icc (-R) R) ?_ fun a ha => ?_
  · refine Measure.integrableOn_of_bounded (M := 2 * v296260 L) measure_Icc_lt_top.ne
      hm.aestronglyMeasurable (ae_of_all _ fun a => ?_)
    rw [Real.norm_eq_abs, abs_le, w499190]
    split_ifs <;> constructor <;> linarith [w694147.w919790 (s a), w694147.w021539 (s a)]
  · exact w782066 hR hl hh ha

theorem w959131 (s s' : ℝ → L) (a : ℝ) :
    rel (s a) (s' a) = w499190 s a - w499190 (fun a => s a ⊓ s' a) a := by
  simp [w499190, rel]

theorem w916877 (s s' : ℝ → L) (a : ℝ) :
    rel (s a) (s' a) = w499190 (fun a => s a ⊔ s' a) a - w499190 s' a := by
  simp [w759258, w499190]

theorem w181190.w170618 (h : w181190 s) (h' : w181190 s') :
    Integrable fun a => rel (s a) (s' a) :=
  (h.w306626.sub (h.v467638 h').w306626).congr
    (ae_of_all _ fun a => (w959131 s s' a).symm)

theorem w181190.w115940 (h : w181190 s) (h' : w181190 s') :
    ∫ a, rel (s a) (s' a) = (∫ a, w499190 s a) - ∫ a, w499190 (fun a => s a ⊓ s' a) a := by
  simp_rw [w959131 s s']
  exact integral_sub h.w306626 (h.v467638 h').w306626

theorem w181190.w289385 (h : w181190 s) (h' : w181190 s') :
    ∫ a, rel (s a) (s' a) = (∫ a, w499190 (fun a => s a ⊔ s' a) a) - ∫ a, w499190 s' a := by
  simp_rw [w916877 s s']
  exact integral_sub (h.v479243 h').w306626 h'.w306626

theorem w072133 : v804745 (0 : w560912 L) 0 :=
  ⟨fun a ha => by simp [w767154, show a ≤ 0 by linarith],
    fun a ha => by simp [w767154, not_le.2 ha]⟩

theorem w181190.w499633 (h : w181190 x.step) : x.v463997 = ∫ a, w499190 x.step a := by
  obtain ⟨R, hR, hl, hh⟩ := h.w447613
  have e := w727992 hR (hl _ le_rfl) (fun a ha => hh a ha.le) (v777704 ⊤)
  simp only [w229852, inf_top_eq, w489059] at e
  rw [w044525, w226703, w120078, one_mul] at e
  have hc : IntervalIntegrable (fun a : ℝ => if a < 0 then v296260 L else 0) volume (-R) R :=
    (show Antitone fun a : ℝ => if a < 0 then v296260 L else 0 from fun a b hab => by
      dsimp only
      split_ifs <;> linarith [w694147.w009076 (L := L)]).intervalIntegrable
  have hi : ∫ a in (-R)..R, (if a < 0 then v296260 L else 0) = R * v296260 L := by
    rw [intervalIntegral.integral_of_le (by linarith),
      show (fun a : ℝ => if a < 0 then v296260 L else 0) = (Iio 0).indicator fun _ => v296260 L from rfl,
      integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, setIntegral_const,
      show Iio 0 ∩ Ioc (-R) R = Ioo (-R) 0 by ext; simp; grind]
    simp [hR]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha => w782066 hR hl hh ha,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith), e]
  unfold w499190
  rw [intervalIntegral.integral_sub (w425643 x.anti).intervalIntegrable hc, hi, v296260]
  ring

theorem w234113 : ∫ a, w499190 (0 : w560912 L).step a = 0 := by
  rw [← w072133.w321324.w499633, w745794]

theorem w181190.w119537 (hx : w181190 x.step) (hy : w181190 y.step) :
    IntegrableOn (w282760 x y) (Ioi 0) := by
  obtain ⟨R, -, -, hh⟩ := hx.w447613
  obtain ⟨R', -, hl', -⟩ := hy.w447613
  have hint : ∀ r, Integrable fun a => rel (x.step a) (y.step (a - r)) :=
    fun r => hx.w170618 (hy.v121055 r)
  have anti : Antitone (w282760 x y) := fun r r' hr => by
    unfold w282760
    exact integral_mono (hint r') (hint r) fun a => w895721 _ (hy.anti (by linarith))
  have zero : ∀ r ∈ Ioi (R + R'), w282760 x y r = 0 := fun r hr =>
    integral_eq_zero_of_ae (ae_of_all _ fun a => by
      by_cases ha : R ≤ a
      · simp [hh a ha, rel]
      · simp [hl' (a - r) (by linarith [mem_Ioi.1 hr]), rel])
  refine (((anti.antitoneOn (Icc 0 (R + R'))).integrableOn_isCompact isCompact_Icc).union
    (integrableOn_zero.congr_fun (fun r hr => (zero r hr).symm) measurableSet_Ioi)).mono_set
    fun r (hr : 0 < r) => (le_or_gt r (R + R')).imp (⟨hr.le, ·⟩) id

theorem w841984 (hx : (range x.step).Finite) :
    ∀ᵐ a, ∀ᶠ b in 𝓝 a, x.step b = x.step a := by
  obtain ⟨n, β, -, -, hβ⟩ := w761673 hx
  filter_upwards [(finite_range β).countable.ae_notMem volume] with a ha
  have : ∀ᶠ b in 𝓝 a, ∀ i, (b ≤ β i ↔ a ≤ β i) := by
    refine eventually_all.2 fun i => ?_
    rcases lt_or_gt_of_ne (fun e => ha ⟨i, e.symm⟩ : a ≠ β i) with h | h
    · filter_upwards [Iio_mem_nhds h] with b hb
      exact iff_of_true hb.le h.le
    · filter_upwards [Ioi_mem_nhds h] with b hb
      exact iff_of_false (not_le.2 hb) (not_le.2 h)
  filter_upwards [this] with b hb
  rw [hβ b, hβ a]
  exact iSup_congr fun i => iSup_congr_Prop (hb i) fun _ => rfl

theorem w524577 : Dense {y : w560912 L | (range y.step).Finite} :=
  w905942

theorem w083121 (hx : (range x.step).Finite) (c : ℝ) : (range (x.v933416 c).step).Finite :=
  hx.subset (by rintro _ ⟨a, rfl⟩; exact ⟨a - c, (w328518 x c a).symm⟩)

theorem v926655 : (range (0 : w560912 L).step).Finite :=
  (toFinite ({⊤, ⊥} : Set L)).subset (by rintro _ ⟨a, rfl⟩; rw [w767154]; split_ifs <;> simp)

theorem w534226 (hx : (range x.step).Finite) (t : ℝ≥0) : (range (t • x).step).Finite := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [w903466.zero_smul' x]
    exact v926655
  · exact hx.subset (by rintro _ ⟨a, rfl⟩; exact ⟨a / t, (w927538 ht x a).symm⟩)

theorem w842354 (c : ℝ) : Isometry fun x : w560912 L => x.v933416 c :=
  Isometry.of_dist_eq fun x y => w600814 x y c

theorem w395044 : Continuous (v463997 : w560912 L → ℝ) :=
  (w491093.comp ((continuous_const (y := (const 1 : w560912 L))).prodMk continuous_id)).congr
    fun x => by simp [w120078]

theorem w598705 : (0 : w560912 L).w219048 = 0 := by
  rw [w560912.w219048, w745794, neg_zero, w352774]

theorem w500733 (t : ℝ≥0) (x : w560912 L) : (t • x).w219048 = t • x.w219048 := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [w903466.zero_smul', w903466.zero_smul', w598705]
  · ext a
    simp only [w560912.w219048, w328518, w064075, w927538 ht]
    congr 1
    field_simp

end w560912
end w357961
