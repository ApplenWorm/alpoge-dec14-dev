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
theorem w476128 : C.cell ∅ = ⊥ := w694147.w974805 (by rw [C.w950659 _ .empty]; simp)
theorem w872841 {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ≤ᵐ[C.ν] F) :
    C.cell E ≤ C.cell F := by
  refine w919496.w427529 (sub_nonpos.2 ?_)
  rw [← C.w391559 E F hE hF, C.w950659 E hE, C.w950659 _ (hE.inter hF)]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [h] with ω hω hE using ⟨hE, hω hE⟩
private theorem w927027 {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ⊆ F) :
    C.cell E ≤ C.cell F := C.w872841 hE hF h.eventuallyLE
private theorem w559314 {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E =ᵐ[C.ν] F) :
    C.cell E = C.cell F := (C.w872841 hE hF h.le).antisymm (C.w872841 hF hE h.symm.le)
private theorem w948958 : v296260 L = C.ν.real Set.univ := by rw [v296260, ← C.w600719, C.w950659 _ .univ]
private theorem w803073 {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : Disjoint E F) :
    Disjoint (C.cell E) (C.cell F) := by
  rw [disjoint_iff, ← C.w391559 E F hE hF, h.inter_eq, C.w476128]
theorem w966704 {E : Set Ω} (hE : MeasurableSet E) : IsCompl (C.cell E) (C.cell Eᶜ) :=
  ⟨C.w803073 hE hE.compl disjoint_compl_right,
    by rw [codisjoint_iff, ← C.w816944 _ _ hE hE.compl, Set.union_compl_self, C.w600719]⟩
theorem w644102 {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) : C.cell (⋃ n, E n) = ⨆ n, C.cell (E n) := by
  have w766448 : ∀ n, MeasurableSet (Set.accumulate E n) := fun n => .biUnion (Set.to_countable _) fun k _ => hE k
  have finite : ∀ n, C.cell (Set.accumulate E n) ≤ ⨆ n, C.cell (E n) := fun n => by
    induction n with
    | zero => rw [Set.accumulate_zero_nat]; exact le_iSup (fun n => C.cell (E n)) 0
    | succ n ih =>
      rw [Set.accumulate_succ, C.w816944 _ _ (w766448 n) (hE _)]
      exact sup_le ih (le_iSup (fun n => C.cell (E n)) _)
  refine (w919496.w088851 (iSup_le fun n => C.w927027 (hE n) (.iUnion hE) (Set.subset_iUnion E n))
    ?_).symm
  rw [C.w950659 _ (.iUnion hE)]
  refine le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp tendsto_measure_iUnion_accumulate)
    fun n => ?_
  exact (C.w950659 _ (w766448 n)).ge.trans (w919496.w472769 (finite n))
theorem w067334 {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) : C.cell (⋂ n, E n) = ⨅ n, C.cell (E n) := by
  have w766448 : ∀ n, MeasurableSet (Set.dissipate E n) := fun n => .biInter (Set.to_countable _) fun k _ => hE k
  have finite : ∀ n, ⨅ n, C.cell (E n) ≤ C.cell (Set.dissipate E n) := fun n => by
    induction n with
    | zero => rw [Set.dissipate_zero_nat]; exact iInf_le (fun n => C.cell (E n)) 0
    | succ n ih =>
      rw [Set.dissipate_succ, C.w391559 _ _ (w766448 n) (hE _)]
      exact le_inf ih (iInf_le (fun n => C.cell (E n)) _)
  refine w919496.w088851 (le_iInf fun n => C.w927027 (.iInter hE) (hE n) (Set.iInter_subset E n)) ?_
  rw [C.w950659 _ (.iInter hE), ← Set.iInter_dissipate]
  refine ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iInter_atTop
    (fun n => (w766448 n).nullMeasurableSet) Set.antitone_dissipate ⟨0, measure_ne_top _ _⟩)) fun n => ?_
  exact (w919496.w472769 (finite n)).trans (C.w950659 _ (w766448 n)).le
private theorem w696542 {g : Ω → ℝ} (hg : Measurable g) (h : MemLp g 2 C.ν) :
    w023178 fun a => C.cell {ω | a ≤ g ω} := by
  refine w960171.w214935 (fun a b hab => C.w927027 (hg measurableSet_Ici) (hg measurableSet_Ici)
    fun ω hω => hab.trans hω) (C.ν.map g) ?_ (fun a => ?_) ?_
  · exact (memLp_map_measure_iff aestronglyMeasurable_id hg.aemeasurable).2 h
  · rw [map_measureReal_apply hg measurableSet_Ici]
    exact C.w950659 _ (hg measurableSet_Ici)
  · rw [map_measureReal_apply hg .univ]
    exact C.w948958
theorem w811403 (f : Lp ℝ 2 C.ν) :
    w023178 fun a => C.cell {ω | a ≤ (Lp.aestronglyMeasurable f).mk f ω} :=
  C.w696542 (Lp.aestronglyMeasurable f).measurable_mk
    ((Lp.memLp f).ae_eq (Lp.aestronglyMeasurable f).ae_eq_mk)
def w499190 (f : Lp ℝ 2 C.ν) : w560912 L := w560912.v376620 (fun a => C.cell {ω | a ≤ (Lp.aestronglyMeasurable f).mk f ω}) (C.w811403 f)
theorem w871590 (f : Lp ℝ 2 C.ν) {g : Ω → ℝ} (hg : Measurable g) (h : f =ᵐ[C.ν] g) (a : ℝ) :
    (C.w499190 f).step a = C.cell {ω | a ≤ g ω} := by
  refine C.w559314 ((Lp.aestronglyMeasurable f).measurable_mk measurableSet_Ici) (hg measurableSet_Ici) ?_
  filter_upwards [h, (Lp.aestronglyMeasurable f).ae_eq_mk] with ω h₁ h₂
  exact congrArg (a ≤ ·) (h₂.symm.trans h₁)
private theorem v538031 {g : Ω → ℝ} (hg : Measurable g) (a : ℝ) : MeasurableSet {ω | a ≤ g ω} := hg measurableSet_Ici
private theorem v153612 (f : Lp ℝ 2 C.ν) : ∃ g : Ω → ℝ, Measurable g ∧ f =ᵐ[C.ν] g :=
  ⟨_, (Lp.aestronglyMeasurable f).measurable_mk, (Lp.aestronglyMeasurable f).ae_eq_mk⟩
private theorem w799964 (f g : Lp ℝ 2 C.ν) : AEMeasurable (fun ω => (f ω, g ω)) C.ν :=
  (Lp.aestronglyMeasurable f).aemeasurable.prodMk (Lp.aestronglyMeasurable g).aemeasurable
theorem w723610 (f g : Lp ℝ 2 C.ν) : w663959 (C.w499190 f) (C.w499190 g) = C.ν.map fun ω => (f ω, g ω) := by
  obtain ⟨f', hf, w160708⟩ := C.v153612 f
  obtain ⟨g', hg, eg⟩ := C.v153612 g
  rw [Measure.map_congr (w160708.prodMk eg)]
  refine w562734 _ _ fun a b => ?_
  rw [map_measureReal_apply (hf.prodMk hg) (measurableSet_Ici.prod measurableSet_Ici), C.w871590 f hf w160708,
    C.w871590 g hg eg, ← C.w391559 _ _ (v538031 hf a) (v538031 hg b), C.w950659 _ ((v538031 hf a).inter (v538031 hg b))]
  rfl
theorem w964579 (f : Lp ℝ 2 C.ν) : (C.w499190 f).v008408 = C.ν.map f := by
  rw [v008408, w723610, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (C.w799964 f f)]
  rfl
theorem w374301 : Isometry C.w499190 := by
  refine .of_dist_eq fun f g => (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [w375710, w723610, integral_map (C.w799964 f g) (by fun_prop), dist_eq_norm,
    ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub f g] with ω h
  rw [h, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, Pi.sub_apply]
theorem w020489 : C.w499190 0 = 0 := by
  ext a
  rw [C.w871590 0 measurable_zero (Lp.coeFn_zero ..), w767154]
  split_ifs with h <;> simp [h, C.w600719, C.w476128]
private theorem w477466 (f g : Lp ℝ 2 C.ν) : C.w499190 (f + g) = C.w499190 f ⊞₂ C.w499190 g ∧
    w530770 (C.w499190 f) (C.w499190 g) = inner ℝ f g ∧ ∀ a : ℝ≥0, C.w499190 ((a : ℝ) • f) = a • C.w499190 f :=
  w345123 (C := Set.univ) (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun v _ w _ => C.w374301.dist_eq v w) C.w020489 trivial trivial
theorem w246466 (f g : Lp ℝ 2 C.ν) : C.w499190 (f + g) = C.w499190 f ⊞₂ C.w499190 g := (C.w477466 f g).1
theorem w308769 (c : ℝ≥0) (f : Lp ℝ 2 C.ν) : C.w499190 ((c : ℝ) • f) = c • C.w499190 f := (C.w477466 f f).2.2 c
theorem w744208 (f g : Lp ℝ 2 C.ν) : w530770 (C.w499190 f) (C.w499190 g) = inner ℝ f g := (C.w477466 f g).2.1
theorem w966982 (f : Lp ℝ 2 C.ν) : w880964 (C.w499190 f) (C.w499190 (-f)) := by
  rw [w880964, ← w246466, add_neg_cancel, w020489]
theorem w104392 (f g : Lp ℝ 2 C.ν) : w746031 (C.w499190 f) (C.w499190 (-f)) (C.w499190 g) :=
  ((C.w966982 f).w584887 _).2 (by rw [w744208, w744208, inner_neg_right, add_neg_cancel])
def w911999 (S : L) : Prop := ∀ E, MeasurableSet E → S = S ⊓ C.cell E ⊔ S ⊓ C.cell Eᶜ
theorem w840473 {E : Set Ω} (hE : MeasurableSet E) : C.w911999 (C.cell E) := fun F hF => by
  rw [← C.w391559 E F hE hF, ← C.w391559 E _ hE hF.compl, ← C.w816944 _ _ (hE.inter hF) (hE.inter hF.compl),
    Set.inter_union_compl]
private theorem w386380 (S : L) {E : Set Ω} (hE : MeasurableSet E) :
    S = S ⊓ C.cell E ⊔ S ⊓ C.cell Eᶜ ↔ val S ≤ val (S ⊓ C.cell E) + val (S ⊓ C.cell Eᶜ) :=
  w960171.w386380 (C.w966704 hE).disjoint S
private theorem w811434 {S : L} {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : S = S ⊓ C.cell F ⊔ S ⊓ C.cell Fᶜ) :
    val (S ⊓ C.cell E) ≤ val (S ⊓ C.cell (E ∩ F)) + val (S ⊓ C.cell (E ∩ Fᶜ)) := by
  rw [C.w391559 E F hE hF, C.w391559 E _ hE hF.compl, ← inf_assoc, ← inf_assoc, ← C.w386380 _ hF]
  exact w960171.w612549 (C.w966704 hF).disjoint h (C.w840473 hE F hF)
private theorem w273484 (S : L) {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : Disjoint E F) : val (S ⊓ C.cell E) + val (S ⊓ C.cell F) ≤ val (S ⊓ C.cell (E ∪ F)) := by
  rw [C.w816944 E F hE hF]
  exact w960171.w805982 (C.w803073 hE hF h) S
private theorem w964109 {S : L} (h : C.w911999 S) : ∃ μ : Measure Ω, μ ≤ C.ν ∧
    ∀ E, MeasurableSet E → μ.real E = val (S ⊓ C.cell E) := by
  have le : ∀ E, MeasurableSet E → val (S ⊓ C.cell E) ≤ C.ν.real E :=
    fun E hE => (w919496.w472769 inf_le_right).trans (C.w950659 E hE).le
  obtain ⟨μ, _, hμ⟩ := w247268 C.ν (fun E => val (S ⊓ C.cell E)) (fun _ _ => w694147.w919790 _) le
    fun E F hE hF w821279 => by
      refine le_antisymm ?_ (C.w273484 S hE hF w821279)
      have := C.w811434 (hE.union hF) hE (h E hE)
      rwa [Set.union_inter_cancel_left, ← Set.sdiff_eq, Set.union_sdiff_cancel_left w821279.le_bot] at this
  refine ⟨μ, Measure.le_iff.2 fun E hE => ?_, hμ⟩
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 ((hμ E hE).le.trans (le E hE))
private theorem w799746 {S : L} {μ : Measure Ω} (le : μ ≤ C.ν)
    (hμ : ∀ E, MeasurableSet E → μ.real E = val (S ⊓ C.cell E)) (f : Lp ℝ 2 C.ν) :
    w530770 (v777704 S) (C.w499190 f) = ∫ ω, f ω ∂μ := by
  have := isFiniteMeasure_of_le C.ν le
  obtain ⟨g, hg, e⟩ := C.v153612 f
  have law : (v163401 ⊥ S (C.w499190 f)).v008408 = μ.map g := w556583 _ fun a => by
    rw [map_measureReal_apply hg measurableSet_Ici, w694147.w044361, w408202, w694147.val_bot, sub_zero, sup_bot_eq,
      C.w871590 f hg e, inf_comm]
    exact hμ _ (v538031 hg a)
  have mean := w382896 ⊥ S (C.w499190 f)
  rw [w390320, w468558, sub_zero, w560912.v463997, law, integral_map hg.aemeasurable (by fun_prop)] at mean
  rw [← mean]
  exact integral_congr_ae ((Measure.absolutelyContinuous_of_le le).ae_eq e).symm
theorem w023243 (S : L) : C.w911999 S ↔ ∀ f, w560912.w911999 (C.w499190 f) (C.w499190 (-f)) S := by
  refine ⟨fun h f => ?_, fun h E hE => ?_⟩
  · obtain ⟨μ, le, hμ⟩ := C.w964109 h
    rw [w560912.w911999, C.w799746 le hμ, C.w799746 le hμ,
      integral_congr_ae ((Measure.absolutelyContinuous_of_le le).ae_le (Lp.coeFn_neg f))]
    simp only [Pi.neg_apply, integral_neg, add_neg_cancel]
  · let f : Lp ℝ 2 C.ν := indicatorConstLp 2 hE (measure_ne_top _ _) 1
    have w766448 : Measurable (E.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hE
    have w160708 : f =ᵐ[C.ν] E.indicator fun _ => 1 := indicatorConstLp_coeFn
    have atom : (C.w499190 f).v008408 {1 / 2} = 0 := by
      rw [w964579, Measure.map_congr w160708, Measure.map_apply w766448 (measurableSet_singleton _)]
      refine measure_mono_null (t := ∅) (fun ω hω => ?_) measure_empty
      by_cases h : ω ∈ E <;> norm_num [h] at hω
    have cut := ((C.w966982 f).w023243 S).1 (h f) _ atom
    rw [C.w871590 f w766448 w160708, C.w871590 (-f) w766448.neg ((Lp.coeFn_neg f).trans w160708.neg)] at cut
    convert cut using 4 <;> ext ω <;> by_cases h : ω ∈ E <;> norm_num [h]
private theorem w699717 {z : w560912 L} (h : ∀ a, C.w911999 (z.step a)) (f : Lp ℝ 2 C.ν) (a : ℝ) :
    C.w911999 ((z ⊞₂ C.w499190 f).step a) :=
  (C.w023243 _).2 fun k =>
    (C.w966982 k).w867545 (fun b => (C.w023243 _).1 (h b) k) (C.w104392 k f) a
section w552288
variable {z : w560912 L} {μ : Measure (Ω × ℝ)} [IsFiniteMeasure μ]
  (w263609 : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a))
  (g : Lp ℝ 2 C.ν) {g' : Ω → ℝ} (hg : Measurable g') (eg : g =ᵐ[C.ν] g')
include w263609 hg eg
private theorem w682214 : (z ⊞₂ C.w499190 g).v008408 = μ.map fun p => p.2 + g' p.1 := by
  have pair : w663959 z (C.w499190 g) = μ.map fun p => (p.2, g' p.1) := w562734 _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), C.w871590 g hg eg, inf_comm,
      ← w263609 _ _ (v538031 hg b)]
    exact congrArg _ (Set.ext fun p => and_comm)
  rw [w773403, pair, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl
private theorem w172046 (h : ∀ a, C.w911999 (z.step a)) {E : Set Ω} (hE : MeasurableSet E) (b : ℝ) :
    μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} ≤ val (C.cell E ⊓ (z ⊞₂ C.w499190 g).step b) := by
  have below : ∀ δ > 0, μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} ≤ val (C.cell E ⊓ (z ⊞₂ C.w499190 g).step (b - δ)) := by
    intro δ hδ
    obtain ⟨m, le, hm⟩ := C.w964109 (C.w699717 h g (b - δ))
    have := isFiniteMeasure_of_le C.ν le
    have w407266 := w960171.w118496 (μ := μ) (ν := m) hg (b := b - δ) hδ (fun s F hF hs => ?_) hE
    · rw [sub_add_cancel] at w407266
      rw [inf_comm, ← hm E hE]
      exact ENNReal.toReal_mono (measure_ne_top _ _) w407266
    refine (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 ((w263609 F _ hF).le.trans ?_)
    refine le_trans (w919496.w472769 (le_inf ?_ inf_le_left)) (hm F hF).ge
    have add := w570824 z (C.w499190 g) (b - δ - s) s
    rw [sub_add_cancel, C.w871590 g hg eg] at add
    exact (le_inf inf_le_right (inf_le_left.trans (C.w927027 hF (v538031 hg s) hs))).trans add
  have lim := ((w960171.w088697 (ρ := (z ⊞₂ C.w499190 g).v008408) b).sub_const
    (val ((z ⊞₂ C.w499190 g).step b))).const_add (val (C.cell E ⊓ (z ⊞₂ C.w499190 g).step b))
  simp only [w212221, sub_self, add_zero] at lim
  refine ge_of_tendsto' lim fun n => ?_
  have pos : (0 : ℝ) < 1 / (n + 1) := Nat.one_div_pos_of_nat
  linarith [below _ pos, w919496.w181751 (C.cell E) ((z ⊞₂ C.w499190 g).anti (sub_le_self b pos.le))]
private theorem w451812 (h : ∀ a, C.w911999 (z.step a)) {E : Set Ω} (hE : MeasurableSet E) (b : ℝ) :
    μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} = val (C.cell E ⊓ (z ⊞₂ C.w499190 g).step b) := by
  have sum : Measurable fun p : Ω × ℝ => p.2 + g' p.1 := by fun_prop
  have inside := C.w172046 w263609 g hg eg h hE b
  have w820286 := C.w172046 w263609 g hg eg h hE.compl b
  have parts := (w960171.w805982 (C.w966704 hE).disjoint ((z ⊞₂ C.w499190 g).step b)).trans
    (w919496.w472769 inf_le_left)
  have split := measureReal_inter_add_sdiff (μ := μ) (s := {p | b ≤ p.2 + g' p.1}) (measurable_fst hE)
  rw [← w212221, C.w682214 w263609 g hg eg, map_measureReal_apply sum measurableSet_Ici, inf_comm _ (C.cell E),
    inf_comm _ (C.cell Eᶜ)] at parts
  rw [Set.sdiff_eq, Set.inter_comm, Set.inter_comm _ (_ᶜ)] at split
  exact le_antisymm inside (le_of_add_le_add_right (parts.trans (split.ge.trans (add_le_add le_rfl w820286))))
end w552288
theorem w255103 {z : w560912 L} (h : ∀ a, C.w911999 (z.step a)) : ∃ μ : Measure (Ω × ℝ), IsFiniteMeasure μ ∧
    μ.map Prod.fst = C.ν ∧ μ.map Prod.snd = z.v008408 ∧
    (∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a)) ∧
    ∀ f g : Lp ℝ 2 C.ν, w663959 (C.w499190 f) (z ⊞₂ C.w499190 g) = μ.map fun p => (f p.1, p.2 + g p.1) := by
  choose m le hm using fun a => C.w964109 (h a)
  have := fun a => isFiniteMeasure_of_le C.ν (le a)
  have anti : Antitone m := fun a b hab => Measure.le_iff.2 fun E hE =>
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1
      ((hm b E hE).le.trans ((w919496.w472769 (inf_le_inf_right _ (z.anti hab))).trans (hm a E hE).ge))
  obtain ⟨μ, fst, hμ⟩ := w960171.w586379 le anti (ρ := z.v008408)
    (fun a => by rw [hm a _ .univ, C.w600719, inf_top_eq, w212221]) (by rw [w501527, C.w948958])
  have fin : IsFiniteMeasure μ := ⟨by
    rw [← Set.preimage_univ (f := Prod.fst), ← Measure.map_apply measurable_fst .univ, fst]
    exact measure_lt_top _ _⟩
  have w263609 : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a) := fun E a hE => by
    rw [Measure.real, hμ E a hE, inf_comm]
    exact hm a E hE
  refine ⟨μ, fin, fst, (w556583 z fun a => ?_).symm, w263609, fun f g => ?_⟩
  · rw [map_measureReal_apply measurable_snd measurableSet_Ici, ← Set.univ_prod, w263609 _ _ .univ, C.w600719,
      top_inf_eq]
  obtain ⟨f', hf, w160708⟩ := C.v153612 f
  obtain ⟨g', hg, eg⟩ := C.v153612 g
  have e : (fun p : Ω × ℝ => (f p.1, p.2 + g p.1)) =ᵐ[μ] fun p => (f' p.1, p.2 + g' p.1) := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable
      (show ∀ᵐ ω ∂μ.map Prod.fst, f ω = f' ω ∧ g ω = g' ω by rw [fst]; exact w160708.and eg)] with p hp
    rw [hp.1, hp.2]
  rw [Measure.map_congr e]
  refine w562734 _ _ fun a b => ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), C.w871590 f hf w160708]
  exact C.w451812 w263609 g hg eg h (v538031 hf a) b
theorem w160584 {z : w560912 L} (h : ∀ a, C.w911999 (z.step a)) (f g : Lp ℝ 2 C.ν) :
    z ⊞₂ C.w499190 f ⊞₂ C.w499190 g = z ⊞₂ C.w499190 (f + g) ∧ ∀ a, C.w911999 ((z ⊞₂ C.w499190 f).step a) :=
  ⟨by rw [(C.w966982 g).w184614 (fun a => (C.w023243 _).1 (h a) g) (C.w104392 g f), w246466],
    C.w699717 h f⟩
def v878620 {L' : Type*} [w694147 L'] (φ : BoundedLatticeHom L L') (w573381 : ∀ a, val (φ a) = val a) : w420018 Ω L' where
  ν := C.ν
  fin := C.fin
  cell E := φ (C.cell E)
  w600719 := by rw [C.w600719]; exact φ.map_top'
  w391559 E F hE hF := by rw [C.w391559 E F hE hF]; exact φ.map_inf' _ _
  w816944 E F hE hF := by rw [C.w816944 E F hE hF]; exact φ.map_sup' _ _
  w950659 E hE := by rw [w573381, C.w950659 E hE]
def v663963 {Ω' : Type*} [MeasurableSpace Ω'] (π : Ω → Ω') (hπ : Measurable π) : w420018 Ω' L where
  ν := C.ν.map π
  fin := inferInstance
  cell E := C.cell (π ⁻¹' E)
  w600719 := C.w600719
  w391559 E F hE hF := C.w391559 _ _ (hπ hE) (hπ hF)
  w816944 E F hE hF := C.w816944 _ _ (hπ hE) (hπ hF)
  w950659 E hE := by rw [C.w950659 _ (hπ hE), map_measureReal_apply hπ hE]
end w420018

end w357961
