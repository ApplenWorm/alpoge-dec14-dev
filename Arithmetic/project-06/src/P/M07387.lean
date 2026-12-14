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
  ⟨x.anti, ⟨_, h.low _ le_rfl⟩, ⟨R + 1, h.high _ (by simp)⟩⟩

theorem w408578 (h : (range x.step).Finite) : w181190 x.step :=
  let ⟨_, hR⟩ := w508773 h
  hR.w321324

theorem w181190.w447613 (h : w181190 s) : ∃ R, 0 ≤ R ∧ (∀ a ≤ -R, s a = ⊤) ∧ ∀ a ≥ R, s a = ⊥ := by
  obtain ⟨a, ha⟩ := h.low
  obtain ⟨b, hb⟩ := h.high
  refine ⟨|a| + |b|, by positivity, fun c hc => top_le_iff.1 (ha ▸ h.anti ?_),
    fun c hc => le_bot_iff.1 (hb ▸ h.anti ?_)⟩
  · linarith [neg_abs_le a, abs_nonneg b]
  · linarith [le_abs_self b, abs_nonneg a]

theorem w181190.v121055 (h : w181190 s) (c : ℝ) : w181190 fun a => s (a - c) := by
  obtain ⟨a, ha⟩ := h.low
  obtain ⟨b, hb⟩ := h.high
  exact ⟨fun _ _ e => h.anti (sub_le_sub_right e c), ⟨a + c, by simpa⟩, ⟨b + c, by simpa⟩⟩

theorem w181190.v467638 (h : w181190 s) (h' : w181190 s') : w181190 fun a => s a ⊓ s' a := by
  obtain ⟨R, -, low, high⟩ := h.w447613
  obtain ⟨R', -, w926000, -⟩ := h'.w447613
  refine ⟨h.anti.inf h'.anti, ⟨min (-R) (-R'), ?_⟩, ⟨R, by rw [high R le_rfl, bot_inf_eq]⟩⟩
  rw [low _ (min_le_left _ _), w926000 _ (min_le_right _ _), inf_idem]

theorem w181190.v479243 (h : w181190 s) (h' : w181190 s') : w181190 fun a => s a ⊔ s' a := by
  obtain ⟨R, -, low, high⟩ := h.w447613
  obtain ⟨R', -, -, w719974⟩ := h'.w447613
  refine ⟨h.anti.sup h'.anti, ⟨-R, by rw [low _ le_rfl, top_sup_eq]⟩, ⟨max R R', ?_⟩⟩
  rw [high _ (le_max_left _ _), w719974 _ (le_max_right _ _), sup_idem]

def w499190 (s : ℝ → L) (a : ℝ) : ℝ := val (s a) - if a < 0 then v296260 L else 0

theorem w181190.w306626 (h : w181190 s) : Integrable (w499190 s) := by
  obtain ⟨R, hR, low, high⟩ := h.w447613
  have h₁ : Antitone fun a => val (s a) := fun a b e => w919496.w472769 (h.anti e)
  have h₂ : Antitone fun a : ℝ => if a < 0 then v296260 L else 0 := fun a b e => by
    dsimp only
    split_ifs with hb ha ha
    exacts [le_rfl, absurd (e.trans_lt hb) ha, w694147.w009076, le_rfl]
  have int : IntegrableOn (w499190 s) (Icc (-R) R) := ((h₁.antitoneOn _).integrableOn_isCompact isCompact_Icc).sub
    ((h₂.antitoneOn _).integrableOn_isCompact isCompact_Icc)
  refine int.integrable_of_forall_notMem_eq_zero fun a ha => ?_
  rcases not_and_or.1 ha with h | h
  · rw [w499190, low a (not_le.1 h).le, ite_eq_left (by linarith), v296260, sub_self]
  · rw [w499190, high a (not_le.1 h).le, ite_eq_right (by linarith), w694147.val_bot, sub_self]

theorem w959131 (s s' : ℝ → L) (a : ℝ) : rel (s a) (s' a) = w499190 s a - w499190 (fun a => s a ⊓ s' a) a := by
  rw [rel, w499190, w499190]; ring

theorem w916877 (s s' : ℝ → L) (a : ℝ) : rel (s a) (s' a) = w499190 (fun a => s a ⊔ s' a) a - w499190 s' a := by
  rw [w759258, w499190, w499190]; ring

theorem w181190.w170618 (h : w181190 s) (h' : w181190 s') : Integrable fun a => rel (s a) (s' a) := by
  simp only [w959131 s s']
  exact h.w306626.sub (h.v467638 h').w306626

theorem w181190.w115940 (h : w181190 s) (h' : w181190 s') :
    ∫ a, rel (s a) (s' a) = (∫ a, w499190 s a) - ∫ a, w499190 (fun a => s a ⊓ s' a) a := by
  simp only [w959131 s s']
  exact integral_sub h.w306626 (h.v467638 h').w306626

theorem w181190.w289385 (h : w181190 s) (h' : w181190 s') :
    ∫ a, rel (s a) (s' a) = (∫ a, w499190 (fun a => s a ⊔ s' a) a) - ∫ a, w499190 s' a := by
  simp only [w916877 s s']
  exact integral_sub (h.v479243 h').w306626 h'.w306626

theorem w072133 : v804745 (0 : w560912 L) 0 :=
  ⟨fun a ha => w747297 (by simpa using ha), fun _ ha => w185575 ha⟩

theorem w234113 : ∫ a, w499190 (0 : w560912 L).step a = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
  rcases lt_or_gt_of_ne (show a ≠ 0 from ha) with h | h
  · rw [w499190, w767154, ite_eq_left h.le, ite_eq_left h, v296260, sub_self, Pi.zero_apply]
  · rw [w499190, w767154, ite_eq_right h.not_ge, ite_eq_right h.not_gt, w694147.val_bot, sub_self, Pi.zero_apply]

theorem w181190.w499633 (h : w181190 x.step) : x.v463997 = ∫ a, w499190 x.step a := by
  have h₀ : w181190 (0 : w560912 L).step := w072133.w321324
  have int : Integrable (fun p : ℝ × ℝ => p.1 - p.2) (w663959 x 0) := (w811940 x 0).sub (w495244 x 0)
  have pos := w848414 x 0
  have neg := w848414 0 x
  rw [w240448 x 0, integral_map measurable_swap.aemeasurable (by fun_prop), h₀.w115940 h,
    w234113] at neg
  rw [h.w115940 h₀] at pos
  have diff : ∫ p, (max (p.1 - p.2) 0 - max (-(p.1 - p.2)) 0) ∂w663959 x 0 = x.v463997 := by
    simp only [max_zero_sub_max_neg_zero_eq_self]
    rw [integral_sub (w811940 x 0) (w495244 x 0), ← w858248, ← w734201, w745794, sub_zero]
  have w318804 : Integrable (fun p : ℝ × ℝ => max (-(p.1 - p.2)) 0) (w663959 x 0) := int.neg.pos_part
  rw [integral_sub int.pos_part w318804, pos] at diff
  simp only [Prod.fst_swap, Prod.snd_swap, inf_comm ((0 : w560912 L).step _)] at neg
  simp only [neg_sub, neg] at diff
  linarith

theorem w181190.w119537 (hx : w181190 x.step) (hy : w181190 y.step) : IntegrableOn (w282760 x y) (Ioi 0) := by
  obtain ⟨R, hR, low, high⟩ := hx.w447613
  obtain ⟨R', hR', w926000, w719974⟩ := hy.w447613
  have w355409 : v804745 x (R + R') := ⟨fun a ha => low a (by linarith), fun a ha => high a (by linarith)⟩
  have w961203 : v804745 y (R + R') := ⟨fun a ha => w926000 a (by linarith), fun a ha => w719974 a (by linarith)⟩
  have anti : Antitone (w282760 x y) := fun r r' e =>
    integral_mono (hx.w170618 (hy.v121055 r')) (hx.w170618 (hy.v121055 r)) fun a =>
      w895721 _ (y.anti (sub_le_sub_left e a))
  refine Integrable.mono' (g := (Ioc 0 (2 * (R + R'))).indicator fun _ => 2 * (R + R') * v296260 L)
    ((integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc).integrableOn
    anti.measurable.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_)
  rw [Real.norm_of_nonneg (w916921 x y r)]
  refine w578960 w355409 w961203 (fun a => ?_) hr
  rw [rel]
  linarith [w694147.w021539 (x.step a), w694147.w919790 (x.step a ⊓ y.step a)]

theorem w841984 (hx : (range x.step).Finite) : ∀ᵐ a, ∀ᶠ b in 𝓝 a, x.step b = x.step a := by
  have anti : Antitone fun a => val (x.step a) := fun a b e => w919496.w472769 (x.anti e)
  filter_upwards [compl_mem_ae_iff.2 (anti.countable_not_continuousAt.measure_zero volume)] with a ha
  have cont : ContinuousAt (fun a => val (x.step a)) a := not_not.1 ha
  have fin : ((val '' range x.step) \ {val (x.step a)}).Finite := (hx.image _).sdiff
  filter_upwards [cont.eventually (fin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)] with b hb
  have e : val (x.step b) = val (x.step a) := by
    by_contra ne
    exact hb ⟨mem_image_of_mem _ (mem_range_self b), ne⟩
  rcases le_total a b with h | h
  · exact w088851 (x.anti h) e.ge
  · exact (w088851 (x.anti h) e.le).symm

theorem w524577 : Dense {y : w560912 L | (range y.step).Finite} :=
  Metric.dense_iff.2 fun x _ hε =>
    let ⟨y, _, hy, _, h⟩ := w020530 x hε
    ⟨y, by rwa [Metric.mem_ball, dist_comm], hy⟩

theorem w083121 (hx : (range x.step).Finite) (c : ℝ) : (range (x.v933416 c).step).Finite :=
  hx.subset (range_subset_iff.2 fun a => mem_range_self (a - c))

theorem v926655 : (range (0 : w560912 L).step).Finite :=
  (toFinite {⊤, ⊥}).subset (range_subset_iff.2 fun a => by rw [w767154]; split_ifs <;> simp)

theorem w534226 (hx : (range x.step).Finite) (t : ℝ≥0) : (range (t • x).step).Finite := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [w903466.v720974]; exact v926655
  · exact hx.subset (range_subset_iff.2 fun a => ⟨a / t, (w927538 ht x a).symm⟩)

theorem w842354 (c : ℝ) : Isometry fun x : w560912 L => x.v933416 c :=
  Isometry.of_dist_eq fun x y => w600814 x y c

theorem w395044 : Continuous (v463997 : w560912 L → ℝ) := by
  have e : (v463997 : w560912 L → ℝ) = fun x => w530770 (const 1) x := funext fun x => by rw [w120078, one_mul]
  rw [e]
  exact w491093.comp (Continuous.prodMk_right _)

theorem w598705 : (0 : w560912 L).w219048 = 0 := by rw [w219048, w745794, neg_zero, w352774]

theorem w500733 (t : ℝ≥0) (x : w560912 L) : (t • x).w219048 = t • x.w219048 := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [w903466.v720974, w903466.v720974, w598705]
  · ext a
    rw [w219048, w219048, w328518, w927538 ht, w927538 ht, w328518, w064075]
    congr 1
    field_simp

end w560912
end w357961
