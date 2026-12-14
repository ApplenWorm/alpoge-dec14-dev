module

public import P.M17602
import P.M28515
import P.M94229
import P.M77897
import P.M46146

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

structure w420018 (Ω : Type*) [MeasurableSpace Ω] (L : Type*) [w694147 L] where
  ν : Measure Ω
  fin : IsFiniteMeasure ν
  cell : Set Ω → L
  w600719 : cell Set.univ = ⊤
  w391559 : ∀ E F, MeasurableSet E → MeasurableSet F → cell (E ∩ F) = cell E ⊓ cell F
  w816944 : ∀ E F, MeasurableSet E → MeasurableSet F → cell (E ∪ F) = cell E ⊔ cell F
  w950659 : ∀ E, MeasurableSet E → val (cell E) = ν.real E
attribute [instance] w420018.fin
namespace w420018
variable {Ω : Type*} [MeasurableSpace Ω] {L : Type*} [w694147 L] (C : w420018 Ω L)
open w903466 w560912
private theorem w756499 {a b : L} (h : a ≤ b) (w573381 : val b ≤ val a) : a = b :=
  (lt_or_eq_of_le h).resolve_left fun hl => absurd w573381 (not_le.2 (w919496.strict hl))

theorem w476128 : C.cell ∅ = ⊥ :=
  (w756499 bot_le (by rw [C.w950659 _ .empty, measureReal_empty, w694147.val_bot])).symm

private theorem w927027 {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E ⊆ F) : C.cell E ≤ C.cell F :=
  inf_eq_left.1 (by rw [← C.w391559 E F hE hF, Set.inter_eq_left.2 h])

theorem w872841 {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ≤ᵐ[C.ν] F) :
    C.cell E ≤ C.cell F := by
  rw [← inf_eq_left, ← C.w391559 E F hE hF]
  exact w756499 (C.w927027 (hE.inter hF) hE Set.inter_subset_left) (by
    rw [C.w950659 _ hE, C.w950659 _ (hE.inter hF)]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono_ae (h.mono fun _ h1 h2 => ⟨h2, h1 h2⟩)))

private theorem w559314 {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E =ᵐ[C.ν] F) : C.cell E = C.cell F :=
  le_antisymm (C.w872841 hE hF h.le) (C.w872841 hF hE h.symm.le)

private theorem w948958 : v296260 L = C.ν.real Set.univ := by
  rw [v296260, ← C.w600719, C.w950659 _ MeasurableSet.univ]

private theorem w803073 {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : Disjoint E F) : Disjoint (C.cell E) (C.cell F) := by
  rw [disjoint_iff, ← C.w391559 E F hE hF, Set.disjoint_iff_inter_eq_empty.1 h, C.w476128]

theorem w966704 {E : Set Ω} (hE : MeasurableSet E) : IsCompl (C.cell E) (C.cell Eᶜ) :=
  ⟨C.w803073 hE hE.compl disjoint_compl_right, codisjoint_iff.2 (by
    rw [← C.w816944 _ _ hE hE.compl, Set.union_compl_self, C.w600719])⟩

private theorem w790917 {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n))
    (k : ℕ) : MeasurableSet (Set.accumulate E k) :=
  .biUnion (Set.to_countable _) fun i _ => hE i

theorem w644102 {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) :
    C.cell (⋃ n, E n) = ⨆ n, C.cell (E n) := by
  have hU := MeasurableSet.iUnion hE
  have step : ∀ k, C.cell (Set.accumulate E k) ≤ ⨆ n, C.cell (E n) := by
    intro k
    induction k with
    | zero => rw [Set.accumulate_zero_nat]; exact le_iSup (fun n => C.cell (E n)) 0
    | succ k ih =>
      rw [Set.accumulate_succ, C.w816944 _ _ (w790917 hE k) (hE _)]
      exact sup_le ih (le_iSup (fun n => C.cell (E n)) _)
  refine (w756499 (iSup_le fun n => C.w927027 (hE n) hU (Set.subset_iUnion E n)) ?_).symm
  rw [C.w950659 _ hU]
  have t := (ENNReal.tendsto_toReal (measure_ne_top C.ν _)).comp
    (tendsto_measure_iUnion_accumulate (μ := C.ν) (s := E))
  exact le_of_tendsto' t fun k => (C.w950659 _ (w790917 hE k)).symm.trans_le
    (w919496.strict.monotone (step k))

theorem w067334 {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) :
    C.cell (⋂ n, E n) = ⨅ n, C.cell (E n) := by
  have hI := MeasurableSet.iInter hE
  have hD : ∀ k, MeasurableSet (Set.dissipate E k) := fun k =>
    .biInter (Set.to_countable _) fun i _ => hE i
  have step : ∀ k, ⨅ n, C.cell (E n) ≤ C.cell (Set.dissipate E k) := by
    intro k
    induction k with
    | zero => rw [Set.dissipate_zero_nat]; exact iInf_le _ 0
    | succ k ih =>
      rw [Set.dissipate_succ, C.w391559 _ _ (hD k) (hE _)]
      exact le_inf ih (iInf_le _ _)
  refine w756499 (le_iInf fun n => C.w927027 hI (hE n) (Set.iInter_subset E n)) ?_
  have t := (ENNReal.tendsto_toReal (measure_ne_top C.ν _)).comp
    (tendsto_measure_iInter_atTop (μ := C.ν) (fun k => (hD k).nullMeasurableSet)
      Set.antitone_dissipate ⟨0, measure_ne_top _ _⟩)
  rw [Set.iInter_dissipate] at t
  rw [C.w950659 _ hI]
  exact ge_of_tendsto' t fun k => (w919496.strict.monotone (step k)).trans_eq (C.w950659 _ (hD k))

private theorem v538031 {g : Ω → ℝ} (hg : Measurable g) (a : ℝ) : MeasurableSet {ω | a ≤ g ω} :=
  measurableSet_le measurable_const hg

private theorem w370292 {g : Ω → ℝ} (hg : Measurable g) (h : MemLp g 2 C.ν) :
    IntegrableOn (fun a => a * C.ν.real {ω | a ≤ g ω}) (Set.Ioi 0) := by
  have hmeas : Measurable fun a : ℝ => a * C.ν.real {ω | a ≤ g ω} :=
    measurable_id.mul (Antitone.measurable fun a b hab =>
      measureReal_mono (fun ω hω => le_trans hab hω))
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  have lc := lintegral_rpow_eq_lintegral_meas_le_mul C.ν (f := fun ω => max (g ω) 0)
    (Filter.Eventually.of_forall fun ω => le_max_right _ _) (hg.max measurable_const).aemeasurable
    two_pos
  have fin : ∫⁻ ω, ENNReal.ofReal (max (g ω) 0 ^ (2 : ℝ)) ∂C.ν < ∞ := by
    refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) h.integrable_sq.hasFiniteIntegral
    rw [Real.rpow_two, Real.enorm_of_nonneg (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by
      rcases le_total (g ω) 0 with hω | hω <;> simp [hω, sq_nonneg])
  rw [lc] at fin
  have e : ∫⁻ t in Set.Ioi 0, C.ν {a | t ≤ max (g a) 0} * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) =
      ∫⁻ t in Set.Ioi 0, C.ν {ω | t ≤ g ω} * ENNReal.ofReal t := by
    refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    norm_num [le_max_iff, not_le.2 (Set.mem_Ioi.1 ht)]
  have w330328 := ENNReal.lt_top_of_mul_ne_top_right fin.ne (ENNReal.ofReal_pos.2 two_pos).ne'
  rw [e] at w330328
  refine (le_of_eq ?_).trans_lt w330328
  refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  have ht' : 0 ≤ t := (Set.mem_Ioi.1 ht).le
  rw [Real.enorm_of_nonneg (mul_nonneg ht' measureReal_nonneg), ENNReal.ofReal_mul ht',
    ofReal_measureReal (measure_ne_top _ _), mul_comm]

private theorem w696542 {g : Ω → ℝ} (hg : Measurable g) (h : MemLp g 2 C.ν) :
    w023178 fun a => C.cell {ω | a ≤ g ω} := by
  have lv := v538031 hg
  refine ⟨fun a b hab => C.w927027 (lv b) (lv a) fun ω hω => le_trans hab hω, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro a
    refine le_antisymm
      (le_iInf₂ fun b hb => C.w927027 (lv a) (lv b) fun ω hω => le_trans (le_of_lt hb) hω) ?_
    have e : {ω | a ≤ g ω} = ⋂ n : ℕ, {ω | a - 1 / ((n : ℝ) + 1) ≤ g ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h n => (sub_le_self _ Nat.one_div_pos_of_nat.le).trans h, le_of_tendsto' (by
        simpa using (tendsto_const_nhds (x := a)).sub tendsto_one_div_add_atTop_nhds_zero_nat)⟩
    rw [e, C.w067334 fun n => lv _]
    exact le_iInf fun n => iInf₂_le _
      (by simp only [Set.mem_Iio]; linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)])
  · refine top_unique ?_
    rw [← C.w600719,
      ← (Set.iUnion_eq_univ_iff (f := fun n : ℕ => {ω | -(n : ℝ) ≤ g ω})).2 fun ω =>
      (exists_nat_ge (-g ω)).imp fun _ hn => neg_le.1 hn, C.w644102 fun n => lv _]
    exact iSup_le fun n => le_iSup (fun a => C.cell {ω | a ≤ g ω}) _
  · refine bot_unique ?_
    rw [← C.w476128,
      ← (Set.iInter_eq_empty_iff (f := fun n : ℕ => {ω | (n : ℝ) ≤ g ω})).2 fun ω =>
      (exists_nat_gt (g ω)).imp fun _ hn => not_le.2 hn, C.w067334 fun n => lv _]
    exact le_iInf fun n => iInf_le (fun a => C.cell {ω | a ≤ g ω}) _
  · exact (C.w370292 hg h).congr_fun (fun a _ => by rw [C.w950659 _ (lv a)])
      measurableSet_Ioi
  · have hG := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).2
        (C.w370292 (g := fun ω => -g ω) hg.neg h.neg)
    rw [show Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 by ext; simp] at hG
    have w573381 : Antitone fun a => val (C.cell {ω | a ≤ g ω}) := fun a b hab =>
      w919496.strict.monotone (C.w927027 (lv b) (lv a) fun ω hω => le_trans hab hω)
    refine Integrable.mono hG
      (measurable_id.mul (measurable_const.sub w573381.measurable)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Iio).2 (Filter.Eventually.of_forall fun a _ => ?_))
    have e : v296260 L - val (C.cell {ω | a ≤ g ω}) = C.ν.real {ω | a ≤ g ω}ᶜ := by
      rw [C.w948958, C.w950659 _ (lv a), measureReal_compl (lv a)]
    simp only [Function.comp_apply, e, norm_mul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg measureReal_nonneg]
    exact mul_le_mul_of_nonneg_left (measureReal_mono fun ω (hω : ¬ a ≤ g ω) =>
      show -a ≤ -g ω from neg_le_neg (not_le.1 hω).le) (abs_nonneg a)

theorem w811403 (f : Lp ℝ 2 C.ν) :
    w023178 fun a => C.cell {ω | a ≤ (Lp.aestronglyMeasurable f).mk f ω} :=
  C.w696542 (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
    ((Lp.memLp f).ae_eq (Lp.aestronglyMeasurable f).ae_eq_mk)

def w499190 (f : Lp ℝ 2 C.ν) : w560912 L :=
  w560912.v376620 (fun a => C.cell {ω | a ≤ (Lp.aestronglyMeasurable f).mk f ω}) (C.w811403 f)

theorem w871590 (f : Lp ℝ 2 C.ν) {g : Ω → ℝ} (hg : Measurable g) (h : f =ᵐ[C.ν] g) (a : ℝ) :
    (C.w499190 f).step a = C.cell {ω | a ≤ g ω} :=
  C.w559314 (v538031 (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable a) (v538031 hg a)
    (((Lp.aestronglyMeasurable f).ae_eq_mk.symm.trans h).mono fun _ hω => congrArg (a ≤ ·) hω)

private theorem v153612 (f : Lp ℝ 2 C.ν) : ∃ g : Ω → ℝ, Measurable g ∧ f =ᵐ[C.ν] g :=
  ⟨_, (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable,
    (Lp.aestronglyMeasurable f).ae_eq_mk⟩

theorem w723610 (f g : Lp ℝ 2 C.ν) : w663959 (C.w499190 f) (C.w499190 g) = C.ν.map fun ω => (f ω, g ω) := by
  obtain ⟨f', hf', w160708⟩ := C.v153612 f
  obtain ⟨g', hg', eg⟩ := C.v153612 g
  rw [Measure.map_congr (w160708.prodMk eg)]
  refine w562734 _ _ fun a b => ?_
  rw [map_measureReal_apply (hf'.prodMk hg') (measurableSet_Ici.prod measurableSet_Ici),
    C.w871590 f hf' w160708, C.w871590 g hg' eg, ← C.w391559 _ _ (v538031 hf' a) (v538031 hg' b),
    C.w950659 _ ((v538031 hf' a).inter (v538031 hg' b))]
  rfl

theorem w964579 (f : Lp ℝ 2 C.ν) : (C.w499190 f).v008408 = C.ν.map f := by
  obtain ⟨f', hf', w160708⟩ := C.v153612 f
  rw [Measure.map_congr w160708]
  refine w556583 _ fun a => ?_
  rw [map_measureReal_apply hf' measurableSet_Ici, C.w871590 f hf' w160708, C.w950659 _ (v538031 hf' a)]
  rfl

theorem w374301 : Isometry C.w499190 := by
  refine Isometry.of_dist_eq fun f g => ?_
  obtain ⟨f', hf', w160708⟩ := C.v153612 f
  obtain ⟨g', hg', eg⟩ := C.v153612 g
  have h1 : dist (C.w499190 f) (C.w499190 g) ^ 2 = ∫ ω, (f' ω - g' ω) ^ 2 ∂C.ν := by
    rw [w375710, w723610, Measure.map_congr (w160708.prodMk eg),
      integral_map (hf'.prodMk hg').aemeasurable
        (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 - p.2) ^ 2).aestronglyMeasurable]
  have h2 : dist f g ^ 2 = ∫ ω, (f' ω - g' ω) ^ 2 ∂C.ν := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub f g, w160708, eg] with ω h hf hg
    rw [h, Pi.sub_apply, hf, hg, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (h1.trans h2.symm)

theorem w020489 : C.w499190 0 = 0 := by
  refine w560912.ext (funext fun a => ?_)
  rw [C.w871590 0 (measurable_zero) (Lp.coeFn_zero ℝ 2 C.ν) a, w560912.w767154]
  split_ifs with h <;> simp [h, C.w600719, C.w476128]

private theorem w477466 (f g : Lp ℝ 2 C.ν) : C.w499190 (f + g) = C.w499190 f ⊞₂ C.w499190 g ∧
    w530770 (C.w499190 f) (C.w499190 g) = inner ℝ f g ∧ ∀ a : ℝ≥0, C.w499190 ((a : ℝ) • f) = a • C.w499190 f :=
  w903466.w345123 (C := Set.univ) (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun v _ w _ => C.w374301.dist_eq v w) C.w020489 trivial trivial

theorem w246466 (f g : Lp ℝ 2 C.ν) : C.w499190 (f + g) = C.w499190 f ⊞₂ C.w499190 g := (C.w477466 f g).1

theorem w308769 (c : ℝ≥0) (f : Lp ℝ 2 C.ν) : C.w499190 ((c : ℝ) • f) = c • C.w499190 f :=
  (C.w477466 f f).2.2 c

theorem w744208 (f g : Lp ℝ 2 C.ν) : w530770 (C.w499190 f) (C.w499190 g) = inner ℝ f g := (C.w477466 f g).2.1

theorem w966982 (f : Lp ℝ 2 C.ν) : w880964 (C.w499190 f) (C.w499190 (-f)) := by
  change C.w499190 f ⊞₂ C.w499190 (-f) = 0
  rw [← C.w246466, add_neg_cancel, C.w020489]

def w911999 (S : L) : Prop := ∀ E, MeasurableSet E → S = S ⊓ C.cell E ⊔ S ⊓ C.cell Eᶜ
theorem w840473 {E : Set Ω} (hE : MeasurableSet E) : C.w911999 (C.cell E) := fun F hF => by
  rw [← C.w391559 _ _ hE hF, ← C.w391559 _ _ hE hF.compl,
    ← C.w816944 _ _ (hE.inter hF) (hE.inter hF.compl), Set.inter_union_compl]

private theorem w273484 {S : L} (h : C.w911999 S) {E F : Set Ω} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (hd : Disjoint E F) :
    val (S ⊓ C.cell (E ∪ F)) = val (S ⊓ C.cell E) + val (S ⊓ C.cell F) := by
  have hU := hE.union hF
  have w772004 : Eᶜ ∩ (E ∪ F) = F := by
    rw [Set.inter_union_distrib_left, Set.compl_inter_self, Set.empty_union,
      Set.inter_eq_right.2 hd.subset_compl_left]
  have e1 : S ⊓ C.cell (E ∪ F) = S ⊓ C.cell E ⊔ S ⊓ C.cell F := by
    conv_lhs => rw [h E hE]
    rw [sup_inf_assoc_of_le _ (inf_le_right.trans (C.w927027 hE hU Set.subset_union_left)),
      inf_assoc,
      ← C.w391559 _ _ hE.compl hU, w772004]
  have m := w919496.w391512 (S ⊓ C.cell E) (S ⊓ C.cell F)
  have hb : S ⊓ C.cell E ⊓ (S ⊓ C.cell F) = ⊥ :=
    le_bot_iff.1 ((inf_le_inf inf_le_right inf_le_right).trans
      (disjoint_iff.1 (C.w803073 hE hF hd)).le)
  rw [hb, w694147.val_bot] at m
  rw [e1]
  linarith

private theorem w355654 {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {μ' : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure μ'] {E : Set α} {F : Set β}
    (h : μ.real E ≤ μ'.real F) : μ E ≤ μ' F :=
  (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 h

private theorem w964109 {S : L} (h : C.w911999 S) : ∃ μ : Measure Ω, μ ≤ C.ν ∧
    ∀ E, MeasurableSet E → μ.real E = val (S ⊓ C.cell E) := by
  obtain ⟨μ, hfin, hμ⟩ := w247268 C.ν (fun E => val (S ⊓ C.cell E))
    (fun I _ => w919790 _)
    (fun I hI => by rw [← C.w950659 _ hI]; exact w919496.strict.monotone inf_le_right)
    (fun E F hE hF hd => C.w273484 h hE hF hd)
  refine ⟨μ, Measure.le_iff.2 fun E hE => w355654 ?_, hμ⟩
  rw [hμ E hE, ← C.w950659 _ hE]
  exact w919496.strict.monotone inf_le_right

theorem w023243 (S : L) : C.w911999 S ↔ ∀ f, w560912.w911999 (C.w499190 f) (C.w499190 (-f)) S := by
  constructor
  · intro h f
    obtain ⟨f', hf', w160708⟩ := C.v153612 f
    have en : (-f : Lp ℝ 2 C.ν) =ᵐ[C.ν] fun ω => -f' ω :=
      (Lp.coeFn_neg f).trans (w160708.mono fun ω hω => by simp [hω])
    refine ((C.w966982 f).w023243 S).2 fun a ha => ?_
    have hE := v538031 hf' a
    have h0 : C.ν (f' ⁻¹' {a}) = 0 := by
      rwa [C.w964579, Measure.map_congr w160708, Measure.map_apply hf' (measurableSet_singleton a)] at ha
    have e : C.cell {ω | -a ≤ -f' ω} = C.cell {ω | a ≤ f' ω}ᶜ :=
      C.w559314 (v538031 hf'.neg _) hE.compl ((measure_eq_zero_iff_ae_notMem.1 h0).mono
        fun ω hω => propext (by simp at hω ⊢; grind))
    rw [C.w871590 f hf' w160708, C.w871590 (-f) (g := fun ω => -f' ω) hf'.neg en, e]
    exact h _ hE
  · intro h E hE
    let f : Lp ℝ 2 C.ν := indicatorConstLp 2 hE (measure_ne_top C.ν E) (1 : ℝ)
    have w160708 : f =ᵐ[C.ν] E.indicator fun _ => (1 : ℝ) := indicatorConstLp_coeFn
    have hm : Measurable (E.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hE
    have en : (-f : Lp ℝ 2 C.ν) =ᵐ[C.ν] fun ω => -E.indicator (fun _ => (1 : ℝ)) ω :=
      (Lp.coeFn_neg f).trans (w160708.mono fun ω hω => by simp [hω])
    have k := ((C.w966982 f).w023243 S).1 (h f) (1 / 2) (by
      rw [C.w964579, Measure.map_congr w160708, Measure.map_apply hm (measurableSet_singleton _)]
      convert measure_empty (μ := C.ν)
      ext ω
      by_cases hω : ω ∈ E <;> norm_num [hω])
    rw [C.w871590 f hm w160708,
      C.w871590 (-f) (g := fun ω => -E.indicator (fun _ => (1 : ℝ)) ω) hm.neg en] at k
    convert k using 4 <;> ext ω <;> by_cases hω : ω ∈ E <;> norm_num [hω]

theorem w104392 (f g : Lp ℝ 2 C.ν) : w746031 (C.w499190 f) (C.w499190 (-f)) (C.w499190 g) := fun a => by
  obtain ⟨g', hg', eg⟩ := C.v153612 g
  rw [C.w871590 g hg' eg]
  exact (C.w023243 _).1 (C.w840473 (v538031 hg' a)) f
private theorem w699717 {z : w560912 L} (h : ∀ a, C.w911999 (z.step a)) (f : Lp ℝ 2 C.ν)
    (a : ℝ) : C.w911999 ((z ⊞₂ C.w499190 f).step a) :=
  (C.w023243 _).2 fun k =>
    (C.w966982 k).w867545 (fun b => (C.w023243 _).1 (h b) k) (C.w104392 k f) a

section w552288
variable {z : w560912 L} {μ : Measure (Ω × ℝ)} [IsFiniteMeasure μ]
  (w263609 : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a))
  (g : Lp ℝ 2 C.ν) {g' : Ω → ℝ} (hg : Measurable g') (eg : g =ᵐ[C.ν] g')
include w263609 hg eg

private theorem w270085 : w663959 z (C.w499190 g) = μ.map fun p => (p.2, g' p.1) := by
  refine w562734 _ _ fun a b => ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  have e : (fun p : Ω × ℝ => (p.2, g' p.1)) ⁻¹' (Set.Ici a ×ˢ Set.Ici b) =
      {ω | b ≤ g' ω} ×ˢ Set.Ici a := by
    ext; simp [and_comm]
  rw [e, w263609 _ _ (v538031 hg b), C.w871590 g hg eg, inf_comm]

private theorem w682214 : (z ⊞₂ C.w499190 g).v008408 = μ.map fun p => p.2 + g' p.1 := by
  rw [w942824 (fun a b => w570824 z (C.w499190 g) a b) (w115079 _ _).le,
    C.w270085 w263609 g hg eg,
    Measure.map_map measurable_add (by fun_prop)]
  rfl

private theorem w172046 (h : ∀ a, C.w911999 (z.step a)) {E : Set Ω}
    (hE : MeasurableSet E) (b : ℝ) :
    μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} ≤ val (C.cell E ⊓ (z ⊞₂ C.w499190 g).step b) := by
  set w := z ⊞₂ C.w499190 g
  have key : ∀ b' δ, 0 < δ →
      μ.real {p | p.1 ∈ E ∧ b' + δ ≤ p.2 + g' p.1} ≤ val (C.cell E ⊓ w.step b') := by
    intro b' δ hδ
    obtain ⟨m, w542088, hm⟩ := C.w964109 (C.w699717 h g b')
    have : IsFiniteMeasure m := isFiniteMeasure_of_le C.ν w542088
    have hs := w960171.w118496 (ν := m) (μ := μ) hg hδ (b := b')
      (fun s E' w745764 hsg => by
        refine w355654 ?_
        rw [w263609 _ _ w745764, hm _ w745764]
        refine w919496.strict.monotone (le_inf ((le_inf inf_le_right (inf_le_left.trans ?_)).trans
          (by simpa using w570824 z (C.w499190 g) (b' - s) s)) inf_le_left)
        rw [C.w871590 g hg eg]; exact C.w927027 w745764 (v538031 hg s) hsg) hE
    have := ENNReal.toReal_mono (measure_ne_top m E) hs
    rwa [← measureReal_def, ← measureReal_def, hm _ hE, inf_comm] at this
  have hanti : Antitone fun n : ℕ => C.cell E ⊓ w.step (b - 2 * (1 / ((n : ℝ) + 1))) :=
    fun n k hnk => inf_le_inf_left _ (w.anti (by gcongr))
  obtain ⟨B, hB, hlim⟩ := w919496.down _ hanti ⟨0, by rintro _ ⟨n, rfl⟩; exact w919790 _⟩
  have w896707 : B ≤ C.cell E ⊓ w.step b := by
    refine le_inf ((hB 0).trans inf_le_left) ?_
    rw [w.left b]
    refine le_iInf₂ fun c hc => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < (b - c) / 2 by linarith [Set.mem_Iio.1 hc])
    exact (hB n).trans (inf_le_right.trans (w.anti (by linarith)))
  refine le_trans (ge_of_tendsto' hlim fun n => ?_) (w919496.strict.monotone w896707)
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
    (key (b - 2 * (1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat)
  rintro p ⟨h1, h2⟩
  exact ⟨h1, le_trans (by linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)]) h2⟩

private theorem w451812 (h : ∀ a, C.w911999 (z.step a)) {E : Set Ω}
    (hE : MeasurableSet E) (b : ℝ) :
    μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} = val (C.cell E ⊓ (z ⊞₂ C.w499190 g).step b) := by
  have l1 := C.w172046 w263609 g hg eg h hE b
  have w079641 := C.w172046 w263609 g hg eg h hE.compl b
  have hm : Measurable fun p : Ω × ℝ => p.2 + g' p.1 := by fun_prop
  have tot : μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} + μ.real {p | p.1 ∈ Eᶜ ∧ b ≤ p.2 + g' p.1} =
      val ((z ⊞₂ C.w499190 g).step b) := by
    have hd : Disjoint {p : Ω × ℝ | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} {p | p.1 ∈ Eᶜ ∧ b ≤ p.2 + g' p.1} :=
      Set.disjoint_left.2 fun p h1 h2 => h2.1 h1.1
    have hB : MeasurableSet {p : Ω × ℝ | p.1 ∈ Eᶜ ∧ b ≤ p.2 + g' p.1} :=
      (measurable_fst hE.compl).inter (measurableSet_le measurable_const hm)
    rw [← measureReal_union hd hB, ← w212221,
      C.w682214 w263609 g hg eg, map_measureReal_apply hm measurableSet_Ici]
    congr 1
    ext p
    by_cases hp : p.1 ∈ E <;> simp [hp]
  have split := C.w273484 (C.w699717 h g b) hE hE.compl disjoint_compl_right
  rw [Set.union_compl_self, C.w600719, inf_top_eq] at split
  rw [inf_comm] at l1 w079641 ⊢
  linarith
end w552288

theorem w255103 {z : w560912 L} (h : ∀ a, C.w911999 (z.step a)) :
    ∃ μ : Measure (Ω × ℝ), IsFiniteMeasure μ ∧
    μ.map Prod.fst = C.ν ∧ μ.map Prod.snd = z.v008408 ∧
    (∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a)) ∧
    ∀ f g : Lp ℝ 2 C.ν, w663959 (C.w499190 f) (z ⊞₂ C.w499190 g) = μ.map fun p => (f p.1, p.2 + g p.1) := by
  choose m w542088 hm using fun a => C.w964109 (h a)
  have (a : ℝ) : IsFiniteMeasure (m a) := isFiniteMeasure_of_le C.ν (w542088 a)
  have anti : Antitone m := fun a b hab => Measure.le_iff.2 fun E hE => w355654 (by
    rw [hm b E hE, hm a E hE]; exact w919496.strict.monotone (inf_le_inf_right _ (z.anti hab)))
  have hρ : ∀ a, (m a).real Set.univ = z.v008408.real (Set.Ici a) := fun a => by
    rw [hm a _ MeasurableSet.univ, C.w600719, inf_top_eq, w212221]
  have hu : C.ν.real Set.univ = z.v008408.real Set.univ := by rw [w501527, C.w948958]
  obtain ⟨μ, hfst, w986391⟩ := w960171.w586379 w542088 anti hρ hu
  have hfin : IsFiniteMeasure μ := by
    rw [← Measure.isFiniteMeasure_map_iff measurable_fst.aemeasurable, hfst]; infer_instance
  have w263609 : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a) :=
    fun E a hE => by rw [measureReal_def, w986391 E a hE, ← measureReal_def, hm a E hE, inf_comm]
  have hsnd : μ.map Prod.snd = z.v008408 := by
    refine (w556583 z fun a => ?_).symm
    rw [map_measureReal_apply measurable_snd measurableSet_Ici, ← Set.univ_prod,
      w263609 _ _ MeasurableSet.univ, C.w600719, top_inf_eq]
  refine ⟨μ, hfin, hfst, hsnd, w263609, fun f g => ?_⟩
  obtain ⟨f', hf', w160708⟩ := C.v153612 f
  obtain ⟨g', hg', eg⟩ := C.v153612 g
  have lift : ∀ {u v : Ω → ℝ}, u =ᵐ[C.ν] v → ∀ᵐ p ∂μ, u p.1 = v p.1 := fun huv =>
    ae_of_ae_map measurable_fst.aemeasurable (by rwa [hfst])
  rw [Measure.map_congr (g := fun p => (f' p.1, p.2 + g' p.1)) (by
    filter_upwards [lift w160708, lift eg] with p h1 h2 using by rw [h1, h2])]
  refine w562734 _ _ fun a b => ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    C.w871590 f hf' w160708, ← C.w451812 w263609 g hg' eg h (v538031 hf' a) b]
  rfl

theorem w160584 {z : w560912 L} (h : ∀ a, C.w911999 (z.step a)) (f g : Lp ℝ 2 C.ν) :
    z ⊞₂ C.w499190 f ⊞₂ C.w499190 g = z ⊞₂ C.w499190 (f + g) ∧ ∀ a, C.w911999 ((z ⊞₂ C.w499190 f).step a) := by
  refine ⟨?_, C.w699717 h f⟩
  rw [C.w246466]
  exact (C.w966982 g).w184614 (fun b => (C.w023243 _).1 (h b) g) (C.w104392 g f)

def v878620 {L' : Type*} [w694147 L'] (φ : BoundedLatticeHom L L') (w573381 : ∀ a, val (φ a) = val a) :
    w420018 Ω L' where
  ν := C.ν
  fin := C.fin
  cell E := φ (C.cell E)
  w600719 := by rw [C.w600719]; exact φ.map_top'
  w391559 E F hE hF := by rw [C.w391559 E F hE hF]; exact φ.map_inf' _ _
  w816944 E F hE hF := by rw [C.w816944 E F hE hF]; exact φ.map_sup' _ _
  w950659 E hE := by simp only [w573381, C.w950659 E hE]
def v663963 {Ω' : Type*} [MeasurableSpace Ω'] (π : Ω → Ω') (hπ : Measurable π) : w420018 Ω' L where
  ν := C.ν.map π
  fin := inferInstance
  cell E := C.cell (π ⁻¹' E)
  w600719 := by simp only [Set.preimage_univ, C.w600719]
  w391559 E F hE hF := by rw [Set.preimage_inter]; exact C.w391559 _ _ (hπ hE) (hπ hF)
  w816944 E F hE hF := by rw [Set.preimage_union]; exact C.w816944 _ _ (hπ hE) (hπ hF)
  w950659 E hE := by rw [C.w950659 _ (hπ hE), map_measureReal_apply hπ hE]
end w420018

end w357961
