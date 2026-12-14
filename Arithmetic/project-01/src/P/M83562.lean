module

public import P.M81167
public import P.M19375

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w560912.w047084
open w903466
variable {L : Type*} [w694147 L]

variable {x x' : w560912 L}

theorem w790498 : w880964 x x' ↔ ∀ᵐ p ∂w663959 x x', p.1 + p.2 = 0 := by
  constructor
  · intro h
    have zero : ∀ᵐ a ∂(0 : w560912 L).v008408, a ∈ Icc (-0 : ℝ) 0 :=
      w323513 (w747297 (by simp)) fun a ha => w185575 ha
    rw [← h, w773403] at zero
    filter_upwards [ae_of_ae_map (by fun_prop) zero] with p hp using by simpa using hp
  · intro h
    refine w196176.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
    rw [w748461, w773403, integral_map (by fun_prop) (by fun_prop)]
    exact integral_eq_zero_of_ae (h.mono fun p hp => by simp [hp])

theorem w961098 (h : w880964 x x') : w663959 x x' = x.v008408.map fun a => (a, -a) := by
  rw [← w687610 x x', Measure.map_map (by fun_prop) measurable_fst]
  refine Measure.map_id.symm.trans (Measure.map_congr ?_)
  filter_upwards [w790498.1 h] with p hp using Prod.ext rfl (eq_neg_of_add_eq_zero_right hp)

theorem w993587 (h : w880964 x x') : x'.v008408 = x.v008408.map Neg.neg := by
  rw [← w362420 x x', w961098 h, Measure.map_map measurable_snd (by fun_prop)]
  rfl

theorem w182818 (h : w880964 x x') : x'.v463997 = -x.v463997 := by
  rw [v463997, w993587 h, integral_map (by fun_prop) (by fun_prop), integral_neg, v463997]

theorem w505832 (h : w880964 x x') (a b : ℝ) : val (x.step a ⊓ x'.step (-b)) = x.v008408.real (Icc a b) := by
  rw [← w076839, w961098 h, map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  congr 1
  ext s
  simp [Prod.le_def]

theorem w982324 (h : w880964 x x') (a : ℝ) : v296260 L ≤ val (x.step a) + val (x'.step (-a)) := by
  have e : val (x'.step (-a)) = x.v008408.real (Iic a) := by
    rw [← w212221, w993587 h, map_measureReal_apply (by fun_prop) measurableSet_Ici]
    congr 1
    ext s
    simp
  have := measureReal_mono (μ := x.v008408) (Iio_subset_Iic_self (a := a))
  rw [w600026] at this
  linarith

theorem w657772 (h : w880964 x x') {a b : ℝ} (hab : x.v008408 (Icc a b) = 0) : x.step a ⊓ x'.step (-b) = ⊥ :=
  w694147.w974805 (by rw [w505832 h, Measure.real, hab, ENNReal.toReal_zero])

private theorem w911969 {S T : L} (h : S ⊓ T = ⊥) : val (S ⊔ T) = val S + val T := by
  rw [← w919496.w391512, h, w694147.val_bot, add_zero]

theorem w297291 (h : w880964 x x') {a : ℝ} (ha : x.v008408 {a} = 0) : IsCompl (x.step a) (x'.step (-a)) := by
  have w231040 := w657772 h (a := a) (b := a) (by rwa [Icc_self])
  exact .of_eq w231040 (w694147.w614521 (by rw [w911969 w231040]; exact w982324 h a))

theorem w152341 (h : w880964 x x') (a : ℝ) : IsCompl (x.step a) (⨆ b ∈ Ioi (-a), x'.step b) := by
  have w231040 : ∀ c < a, x.step a ⊓ x'.step (-c) = ⊥ := fun c hc =>
    w657772 h (by rw [Icc_eq_empty hc.not_ge, measure_empty])
  refine .of_eq ?_ (w694147.w614521 ?_)
  · have : Nonempty (Ioi (-a)) := ⟨⟨-a + 1, by simp⟩⟩
    have dir : Directed (· ≤ ·) fun b : Ioi (-a) => x'.step b :=
      (x'.anti.comp_monotone (Subtype.mono_coe _)).directed_le
    rw [iSup_subtype', w694147.w140345 dir]
    exact iSup_eq_bot.2 fun b => by simpa using w231040 (-b) (neg_lt.1 b.2)
  · rw [← add_le_add_iff_right (val (x.step a))]
    refine w432727 (f := fun _ => v296260 L + val (x.step a)) (.of_forall fun c hc => ?_) tendsto_const_nhds
      ((w945007 x a).const_add _)
    have h₁ := w911969 (w231040 c hc)
    have h₂ := w472769 (sup_le_sup_left
      (le_iSup₂ (f := fun b (_ : b ∈ Ioi (-a)) => x'.step b) (-c) (neg_lt_neg hc)) (x.step a))
    linarith [w982324 h c]

private theorem w648895 {a b : ℝ} (h : IsCompl (x.step a) (x'.step b)) :
    ∀ᵐ p ∂w663959 x x', ¬(a ≤ p.1 ∧ b ≤ p.2) ∧ (a ≤ p.1 ∨ b ≤ p.2) := by
  have meet : (w663959 x x').real (Ici a ×ˢ Ici b) = 0 := by rw [w076839, h.inf_eq_bot, w694147.val_bot]
  have m₁ : MeasurableSet (Ici a ×ˢ (univ : Set ℝ)) := measurableSet_Ici.prod .univ
  have m₂ : MeasurableSet ((univ : Set ℝ) ×ˢ Ici b) := .prod .univ measurableSet_Ici
  have join : (w663959 x x').real (Ici a ×ˢ univ ∪ univ ×ˢ Ici b)ᶜ = 0 := by
    have e := measureReal_union_add_inter (μ := w663959 x x') (s := Ici a ×ˢ univ) m₂
    rw [prod_inter_prod, inter_univ, univ_inter, meet, w229428, w509481,
      ← w911969 h.inf_eq_bot, h.sup_eq_top, add_zero] at e
    rw [measureReal_compl (m₁.union m₂), e, w650176, v296260, sub_self]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 meet),
    measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 join)] with p h₁ h₂
  exact ⟨h₁, (not_not.1 h₂).imp And.left And.right⟩

theorem w750518 {D : Set ℝ} (hD : Dense D) (h : ∀ a ∈ D, IsCompl (x.step a) (x'.step (-a))) : w880964 x x' := by
  obtain ⟨E, sub, count, hE⟩ := hD.exists_countable_dense_subset
  refine w790498.2 ?_
  filter_upwards [(ae_ball_iff count).2 fun a ha => w648895 (h a (sub ha))] with p hp
  rcases lt_trichotomy (-p.2) p.1 with hlt | heq | hlt
  · obtain ⟨a, ha, h₁, h₂⟩ := hE.exists_between hlt
    exact absurd ⟨h₂.le, by linarith⟩ (hp a ha).1
  · linarith
  · obtain ⟨a, ha, h₁, h₂⟩ := hE.exists_between hlt
    rcases (hp a ha).2 with h₃ | h₃ <;> linarith

theorem w438148 (h : w880964 x x') (φ : ℝ → ℝ) (hφ : w143928 φ) (hφ' : w143928 fun a => -φ (-a)) :
    w880964 (comp φ hφ x) (comp _ hφ' x') := by
  have w766448 : Measurable fun p : ℝ × ℝ => (φ p.1, -φ (-p.2)) :=
    (hφ.mono.measurable.comp measurable_fst).prodMk (hφ'.mono.measurable.comp measurable_snd)
  rw [w790498, w658064, ae_map_iff w766448.aemeasurable (measurableSet_eq_fun (by fun_prop) measurable_const)]
  filter_upwards [w790498.1 h] with p hp
  rw [neg_eq_of_add_eq_zero_left hp, add_neg_cancel]

theorem w419733 (x : w560912 L) : ∀ᵐ a, x.v008408 {a} = 0 := by
  have count : {a | 0 < x.v008408 {a}}.Countable :=
    Measure.countable_meas_pos_of_disjoint_iUnion (fun a => measurableSet_singleton a)
      fun _ _ h => disjoint_singleton.2 h
  filter_upwards [count.ae_notMem volume] with a ha using nonpos_iff_eq_zero.1 (not_lt.1 ha)

end w357961.w560912.w047084
