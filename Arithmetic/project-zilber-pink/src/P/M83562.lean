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
  have hi : Integrable (fun p : ℝ × ℝ => (p.1 + p.2) ^ 2) (w663959 x x') :=
    ((w317781 x x').add (w039952 x x')).integrable_sq
  rw [w880964, ← w196176, ← pow_eq_zero_iff two_ne_zero, w748461, w773403,
    integral_map (by fun_prop) (by fun_prop),
    integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi]
  simp [EventuallyEq]

theorem w961098 (h : w880964 x x') : w663959 x x' = x.v008408.map fun a => (a, -a) := by
  rw [← w687610 x x', Measure.map_map (by fun_prop) measurable_fst]
  refine Measure.map_id.symm.trans (Measure.map_congr ?_)
  filter_upwards [w790498.1 h] with p hp
  exact Prod.ext rfl (by simp; linarith)

theorem w993587 (h : w880964 x x') : x'.v008408 = x.v008408.map Neg.neg := by
  rw [← w362420 x x', w961098 h, Measure.map_map measurable_snd (by fun_prop)]
  rfl

theorem w182818 (h : w880964 x x') : x'.v463997 = -x.v463997 := by
  rw [w734201 x x', w858248 x x', ← integral_neg]
  exact integral_congr_ae (by filter_upwards [w790498.1 h] with p hp; linarith)

theorem w505832 (h : w880964 x x') (a b : ℝ) :
    val (x.step a ⊓ x'.step (-b)) = x.v008408.real (Icc a b) := by
  rw [← w076839, w961098 h,
    map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  congr 1
  ext
  simp

theorem w982324 (h : w880964 x x') (a : ℝ) : v296260 L ≤ val (x.step a) + val (x'.step (-a)) := by
  have h2 : val (x'.step (-a)) = x.v008408.real (Iic a) := by
    rw [← w212221, w993587 h, map_measureReal_apply measurable_neg measurableSet_Ici]
    simp
  linarith [w600026 x a, measureReal_mono (μ := x.v008408) (Iio_subset_Iic_self (a := a))]

theorem w657772 (h : w880964 x x') {a b : ℝ} (hab : x.v008408 (Icc a b) = 0) :
    x.step a ⊓ x'.step (-b) = ⊥ :=
  w694147.w974805 (by rw [w505832 h, measureReal_def, hab]; simp)

private theorem w911969 {S T : L} (h : S ⊓ T = ⊥) : val (S ⊔ T) = val S + val T := by
  simpa [h, w694147.val_bot] using w919496.w391512 S T

theorem w297291 (h : w880964 x x') {a : ℝ} (ha : x.v008408 {a} = 0) :
    IsCompl (x.step a) (x'.step (-a)) := by
  have hd : x.step a ⊓ x'.step (-a) = ⊥ := w657772 h (by rwa [Icc_self])
  exact IsCompl.of_eq hd
    (w694147.w614521 ((w982324 h a).trans (w911969 hd).ge))

private def v834982 (c : ℝ) : ℝ → ℝ := fun b => if c < b then 1 else 0

private theorem w251737 (c : ℝ) : w143928 (v834982 c) where
  mono b d _ := by
    unfold v834982
    split_ifs <;> linarith
  w127987 := ⟨1, fun b => by
    unfold v834982
    split_ifs <;> simp
    positivity⟩

private theorem w449723 {c b : ℝ} : 1 ≤ v834982 c b ↔ c < b := by
  unfold v834982
  split_ifs <;> simp [*]

private theorem w434915 : w143928 (id : ℝ → ℝ) :=
  ⟨monotone_id, 1, fun a => by simp only [id, one_mul]; linarith⟩

theorem w152341 (h : w880964 x x') (a : ℝ) : IsCompl (x.step a) (⨆ b ∈ Ioi (-a), x'.step b) := by
  have hl := w251737 (-a)
  have hlm := hl.mono.measurable
  have hT : (comp _ hl x').step 1 = ⨆ b ∈ Ioi (-a), x'.step b := by
    simp [w900059, w449723]
  have key := w658064 id _ w434915 hl x x'
  rw [v637671, w961098 h, Measure.map_map (by fun_prop) (by fun_prop)] at key
  have hT' : val (⨆ b ∈ Ioi (-a), x'.step b) = x.v008408.real (Iio a) := by
    rw [← hT, ← w509481 x, key,
      map_measureReal_apply (by fun_prop) (MeasurableSet.univ.prod measurableSet_Ici)]
    congr 1
    ext
    simp [w449723]
  have hinf : val (x.step a ⊓ ⨆ b ∈ Ioi (-a), x'.step b) = 0 := by
    rw [← hT, ← w076839 x, key,
      map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
    convert measureReal_empty (μ := x.v008408)
    ext
    simp [w449723]
  have hd := w694147.w974805 hinf.le
  refine IsCompl.of_eq hd (w694147.w614521 ?_)
  rw [w911969 hd, hT']
  linarith [w600026 x a]

private theorem w648895 {a b : ℝ} (h : IsCompl (x.step a) (x'.step b)) :
    ∀ᵐ p ∂w663959 x x', ¬(a ≤ p.1 ∧ b ≤ p.2) ∧ (a ≤ p.1 ∨ b ≤ p.2) := by
  have hinf : (w663959 x x').real (Ici a ×ˢ Ici b) = 0 := by
    rw [w076839, h.inf_eq_bot, w694147.val_bot]
  have hu := measureReal_union_add_inter (μ := w663959 x x') (s := Ici a ×ˢ (univ : Set ℝ))
    (MeasurableSet.univ.prod (measurableSet_Ici (a := b)))
  rw [prod_inter_prod, inter_univ, univ_inter, hinf, w229428, w509481] at hu
  have hc : (w663959 x x').real (Ici a ×ˢ univ ∪ univ ×ˢ Ici b)ᶜ = 0 := by
    rw [measureReal_compl
      ((measurableSet_Ici.prod .univ).union (MeasurableSet.univ.prod measurableSet_Ici)), w650176]
    linarith [h.sup_eq_top ▸ w911969 h.inf_eq_bot, show val (⊤ : L) = v296260 L from rfl]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 hinf),
    mem_ae_iff.2 ((measureReal_eq_zero_iff).1 hc)] with p h1 h2
  exact ⟨h1, by simpa using h2⟩

theorem w750518 {D : Set ℝ} (hD : Dense D)
    (h : ∀ a ∈ D, IsCompl (x.step a) (x'.step (-a))) : w880964 x x' := by
  obtain ⟨t, w250137, htc, htd⟩ := hD.exists_countable_dense_subset
  have := htc.to_subtype
  rw [w790498]
  filter_upwards [ae_all_iff.2 fun a : t => w648895 (h a (w250137 a.2))] with p hp
  by_contra w713276
  rcases lt_or_gt_of_ne w713276 with hlt | hgt
  · obtain ⟨a, ha, h1, h2⟩ := htd.exists_between (show p.1 < -p.2 by linarith)
    rcases (hp ⟨a, ha⟩).2 with h3 | h3 <;> simp only at h3 <;> linarith
  · obtain ⟨a, ha, h1, h2⟩ := htd.exists_between (show -p.2 < p.1 by linarith)
    exact (hp ⟨a, ha⟩).1 ⟨h2.le, by simp only; linarith⟩

theorem w438148 (h : w880964 x x') (φ : ℝ → ℝ) (hφ : w143928 φ) (hφ' : w143928 fun a => -φ (-a)) :
    w880964 (comp φ hφ x) (comp _ hφ' x') := by
  have w584886 := hφ.mono.measurable
  have w163439 := hφ'.mono.measurable
  rw [w790498, w658064,
    ae_map_iff (by fun_prop) (measurableSet_eq_fun (by fun_prop) measurable_const)]
  filter_upwards [w790498.1 h] with p hp
  simp [show -p.2 = p.1 by linarith]

theorem w419733 (x : w560912 L) : ∀ᵐ a, x.v008408 {a} = 0 := by
  have hc : Set.Countable {a : ℝ | 0 < x.v008408 {a}} :=
    Measure.countable_meas_pos_of_disjoint_iUnion (fun _ => measurableSet_singleton _)
      (fun a b hab => disjoint_singleton.2 hab)
  rw [ae_iff]
  simpa [pos_iff_ne_zero] using hc.measure_zero volume

end w357961.w560912.w047084
