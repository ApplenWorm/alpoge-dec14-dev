module
public import P.M73108
public import P.M77897

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 w919496 w560912

private theorem w758572 {a : ℝ} : (∀ n : ℕ, a ≤ 1 / ((n : ℝ) + 1)) ↔ a ≤ 0 := by
  refine ⟨fun h => le_of_not_gt fun ha => ?_, fun h n => h.trans Nat.one_div_pos_of_nat.le⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt ha
  linarith [h N]

private theorem w814544 {u v c : ℝ} (h : c < u + v) :
    ∃ a b : ℚ, (a : ℝ) ≤ u ∧ (b : ℝ) ≤ v ∧ c < a + b := by
  obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (show u - (u + v - c) / 2 < u by linarith)
  obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (show v - (u + v - c) / 2 < v by linarith)
  exact ⟨a, b, ha'.le, hb'.le, by linarith⟩

private theorem w290474 {L : Type*} [w694147 L] (x y : w560912 L) (a b : ℝ) :
    (w663959 x y).real (Ici a ×ˢ univ ∪ univ ×ˢ Ici b) = val (x.step a ⊔ y.step b) := by
  have e := measureReal_union_add_inter (μ := w663959 x y) (s := Ici a ×ˢ univ)
    (MeasurableSet.univ.prod (measurableSet_Ici (a := b)))
  rw [prod_inter_prod, inter_univ, univ_inter, w076839, w229428, w509481] at e
  linarith [w919496.w391512 (x.step a) (y.step b)]

private theorem w943354 {L : Type*} [w694147 L] (a b c : L) : rel (a ⊓ b) c + rel a (c ⊔ b) ≤ rel a c := by
  have m := w919496.w391512 (a ⊓ b) (a ⊓ c)
  have le : a ⊓ b ⊔ a ⊓ c ≤ a ⊓ (c ⊔ b) :=
    sup_le (inf_le_inf_left _ le_sup_right) (inf_le_inf_left _ le_sup_left)
  rw [← inf_inf_distrib_left] at m
  simp only [w919496.rel, inf_assoc]
  linarith [w919496.w472769 le]

theorem w376950 {X : Type*} [MeasurableSpace X] {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {C : ℕ → Set X} (anti : Antitone C) (w766448 : ∀ n, MeasurableSet (C n)) {D : Set X}
    (h : ∀ n, ν.real D ≤ μ.real (C n)) : ν.real D ≤ μ.real (⋂ n, C n) :=
  ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iInter_atTop (fun n => (w766448 n).nullMeasurableSet) anti
        ⟨0, measure_ne_top μ _⟩)) h

theorem w725051 {X J : Type*} [MeasurableSpace X] [Countable J] {μ : Measure X}
    [IsFiniteMeasure μ] {A : J → Set X} {c : ℝ} (h : ∀ s : Finset J, μ.real (⋃ j ∈ s, A j) ≤ c) :
    μ.real (⋃ j, A j) ≤ c := by
  rw [iUnion_eq_iUnion_finset]
  exact le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iUnion_atTop fun _ _ h => biUnion_subset_biUnion_left h)) h

theorem w624217 {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (fst : μ.map Prod.fst = ν.map Prod.fst) (snd : μ.map Prod.snd = ν.map Prod.snd)
    (hi : ∀ c c', ν.real (Ioi c ×ˢ Ioi c') ≤ μ.real (Ici c ×ˢ Ici c'))
    (hs : ∀ c c', ν.real (Ioi c ×ˢ univ ∪ univ ×ˢ Ioi c') ≤ μ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c')) : μ = ν := by
  have m1 (a : ℝ) : μ.real (Ici a ×ˢ univ) = ν.real (Ici a ×ˢ univ) := by
    rw [prod_univ, ← map_measureReal_apply measurable_fst measurableSet_Ici, fst,
      map_measureReal_apply measurable_fst measurableSet_Ici]
  have w066881 (b : ℝ) : μ.real (univ ×ˢ Ici b) = ν.real (univ ×ˢ Ici b) := by
    rw [univ_prod, ← map_measureReal_apply measurable_snd measurableSet_Ici, snd,
      map_measureReal_apply measurable_snd measurableSet_Ici]
  have sh (a : ℝ) {m n : ℕ} (hmn : m ≤ n) : Ici (a - 1 / ((n : ℝ) + 1)) ⊆ Ici (a - 1 / ((m : ℝ) + 1)) :=
    Ici_subset_Ici.2 (sub_le_sub_left (Nat.one_div_le_one_div hmn) a)
  have low (a : ℝ) (n : ℕ) : Ici a ⊆ Ioi (a - 1 / ((n : ℝ) + 1)) :=
    Ici_subset_Ioi.2 (sub_lt_self a Nat.one_div_pos_of_nat)
  refine w560912.w547726 fun c c' => le_antisymm ?_ ?_
  · have U : ν.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') ≤ μ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') := by
      convert w376950 (μ := μ)
        (C := fun n : ℕ => Ici (c - 1 / ((n : ℝ) + 1)) ×ˢ univ ∪ univ ×ˢ Ici (c' - 1 / ((n : ℝ) + 1)))
        (fun m n hmn => union_subset_union (prod_mono (sh c hmn) subset_rfl) (prod_mono subset_rfl (sh c' hmn)))
        (fun n => (measurableSet_Ici.prod .univ).union (MeasurableSet.univ.prod measurableSet_Ici))
        fun n => (measureReal_mono (union_subset_union (prod_mono (low c n) subset_rfl)
          (prod_mono subset_rfl (low c' n)))).trans (hs _ _) using 2
      ext p
      simp_rw [mem_iInter, mem_union, mem_prod, mem_Ici, mem_univ, and_true, true_and, sub_le_iff_le_add,
        ← sub_le_iff_le_add', ← min_le_iff, w758572, min_le_iff, sub_nonpos]
    have hB : MeasurableSet (univ ×ˢ Ici c' : Set (ℝ × ℝ)) := MeasurableSet.univ.prod measurableSet_Ici
    have w371007 := measureReal_union_add_inter (μ := μ) (s := Ici c ×ˢ univ) hB
    have w475920 := measureReal_union_add_inter (μ := ν) (s := Ici c ×ˢ univ) hB
    rw [prod_inter_prod, inter_univ, univ_inter] at w371007 w475920
    linarith [m1 c, w066881 c']
  · convert w376950 (μ := μ)
      (C := fun n : ℕ => Ici (c - 1 / ((n : ℝ) + 1)) ×ˢ Ici (c' - 1 / ((n : ℝ) + 1)))
      (fun m n hmn => prod_mono (sh c hmn) (sh c' hmn)) (fun n => measurableSet_Ici.prod measurableSet_Ici)
      fun n => (measureReal_mono (prod_mono (low c n) (low c' n))).trans (hi _ _) using 2
    ext p
    simp_rw [mem_iInter, mem_prod, mem_Ici, forall_and, sub_le_iff_le_add, ← sub_le_iff_le_add',
      w758572, sub_nonpos]

structure w304782 {L : Type*} [w694147 L] (𝒜 ℬ : Sublattice L) : Prop where
  bot : ⊥ ∈ 𝒜
  top : ⊤ ∈ 𝒜
  bot' : ⊥ ∈ ℬ
  top' : ⊤ ∈ ℬ
  mul : ∀ U ∈ 𝒜, ∀ V ∈ ℬ, val (U ⊓ V) = val U * val V

namespace w304782
variable {L : Type*} [w694147 L] {𝒜 ℬ : Sublattice L} (h : w304782 𝒜 ℬ)
include h

theorem v185881 {U U' V : L} (hU : U ∈ 𝒜) (hU' : U' ∈ 𝒜) (hV : V ∈ ℬ) : (U ⊔ U') ⊓ V ≤ U ⊓ V ⊔ U' ⊓ V := by
  refine (w919496.w088851 (sup_le (inf_le_inf_right _ le_sup_left)
      (inf_le_inf_right _ le_sup_right)) ?_).ge
  have m1 := w919496.w391512 (U ⊓ V) (U' ⊓ V)
  have w066881 := w919496.w391512 U U'
  rw [← inf_inf_distrib_right, h.mul _ (𝒜.inf_mem hU hU') _ hV, h.mul _ hU _ hV, h.mul _ hU' _
      hV] at m1
  rw [h.mul _ (𝒜.sup_mem hU hU') _ hV]
  linear_combination val V * w066881 - m1

variable {y y' z z' : w560912 L} (hy : ∀ a, y.step a ∈ 𝒜) (hz : ∀ a, z.step a ∈ ℬ)
include hy hz

theorem w173550 : w663959 y z = y.v008408.prod z.v008408 :=
  w562734 y z (μ := y.v008408.prod z.v008408) fun a b => by
    rw [measureReal_prod_prod, w212221, w212221, h.mul _ (hy a) _ (hz b)]

variable (hy' : ∀ a, y'.step a ∈ 𝒜) (hz' : ∀ a, z'.step a ∈ ℬ)
include hy' hz'

theorem w744096 {J : Type*} (s : Finset J) {U V : J → L} {A B : J → Set (ℝ × ℝ)} (hU : ∀ j, v088177 y y' (U j) (A j))
    (hV : ∀ j, v088177 z z' (V j) (B j)) {W : L} (hW : ∀ j ∈ s, U j ⊓ V j ≤ W) {U₀ w571252 w915289 : L}
    {A₀ w912200 w139207 : Set (ℝ × ℝ)} (h₀ : v088177 y y' U₀ A₀) (hp : v088177 z z' w571252 w912200) (hm : v088177 z z' w915289 w139207)
    (w783065 : U₀ ⊓ w571252 ≤ W) :
    ((w663959 y y').prod (w663959 z z')).real ((A₀ ×ˢ univ ∪ ⋃ j ∈ s, A j ×ˢ B j) ∩ univ ×ˢ (w912200 \ w139207)) ≤
      rel (W ⊓ w571252) w915289 := by
  classical
  induction s using Finset.induction_on generalizing U₀ w571252 w915289 A₀ w912200 w139207 with
  | empty =>
    have hU₀ := h₀.v509008 h.bot h.top hy hy'
    have d : (w663959 z z').real (w912200 \ w139207) = val w571252 - val (w571252 ⊓ w915289) := by
      rw [hp.v994837, (hp.v467638 hm).v994837]
      linarith [measureReal_inter_add_sdiff (μ := w663959 z z') (s := w912200) hm.v481729]
    have r := w919496.w473026 (le_inf w783065 inf_le_right : U₀ ⊓ w571252 ≤ W ⊓ w571252) w915289
    rw [w919496.rel, inf_assoc, h.mul _ hU₀ _ (hp.v509008 h.bot' h.top' hz hz'),
      h.mul _ hU₀ _ ((hp.v467638 hm).v509008 h.bot' h.top' hz hz')] at r
    rw [show (⋃ j ∈ (∅ : Finset J), A j ×ˢ B j) = ∅ by simp, union_empty, prod_inter_prod, inter_univ,
      univ_inter, measureReal_prod_prod, d, ← h₀.v994837, mul_sub]
    exact r
  | insert k s hk ih =>
    have hs : ∀ j ∈ s, U j ⊓ V j ≤ W := fun j hj => hW j (Finset.mem_insert_of_mem hj)
    have w674330 := ih (hW := hs) (h₀ := h₀.v479243 (hU k)) (hp := hp.v467638 (hV k)) (hm := hm)
      (w783065 := (h.v185881 (h₀.v509008 h.bot h.top hy hy') ((hU k).v509008 h.bot h.top hy hy')
        ((hp.v467638 (hV k)).v509008 h.bot' h.top' hz hz')).trans (sup_le
            ((inf_le_inf_left _ inf_le_left).trans w783065)
        ((inf_le_inf_left _ inf_le_right).trans (hW k (Finset.mem_insert_self k s)))))
    have w399631 := ih (hW := hs) (h₀ := h₀) (hp := hp) (hm := hm.v479243 (hV k)) (w783065 := w783065)
    rw [← inf_assoc] at w674330
    refine le_of_eq_of_le (measureReal_inter_add_sdiff (t := univ ×ˢ B k)
      (MeasurableSet.univ.prod (hV k).v481729) (measure_ne_top _ _)).symm
      ((add_le_add (le_of_eq_of_le ?_ w674330) (le_of_eq_of_le ?_ w399631)).trans (w943354 _ _ _))
    all_goals
      congr 1
      ext ⟨u, v⟩
      simp
      tauto

theorem w463337 {J : Type*} [Countable J] (p q : J → v363350) {W : L}
    (hW : ∀ j, v394629 y y' (p j) ⊓ v394629 z z' (q j) ≤ W) :
    ((w663959 y y').prod (w663959 z z')).real (⋃ j, w098123 (p j) ×ˢ w098123 (q j)) ≤ val W := by
  refine w725051 fun s => ?_
  have := h.w744096 hy hz hy' hz' s (A := fun j => w098123 (p j)) (B := fun j => w098123 (q j))
    (hU := fun j => v088177.w744632 (p j)) (hV := fun j => v088177.w744632 (q j))
        (hW := fun j _ => hW j)
    (h₀ := v088177.v906890) (hp := v088177.top) (hm := v088177.v906890) (w783065 := inf_le_left.trans bot_le)
  simpa [w919496.rel, w694147.val_bot] using this

theorem w209354 (c c' : ℝ) :
    ((w663959 y y').prod (w663959 z z')).real ((fun r => r.1 + r.2) ⁻¹' Ioi c ×ˢ Ioi c') ≤
      val ((y ⊞₂ z).step c ⊓ (y' ⊞₂ z').step c') := by
  refine (measureReal_mono ?_).trans (h.w463337 hy hz hy' hz'
    (J := {r : ℚ × ℚ × ℚ × ℚ // c < r.1 + r.2.2.1 ∧ c' < r.2.1 + r.2.2.2})
    (fun j => (((j.1.1 : ℝ) : WithBot ℝ), ((j.1.2.1 : ℝ) : WithBot ℝ)))
    (fun j => (((j.1.2.2.1 : ℝ) : WithBot ℝ), ((j.1.2.2.2 : ℝ) : WithBot ℝ))) fun j => ?_)
  · intro r hr
    simp at hr
    obtain ⟨a, b, ha, hb, hab⟩ := w814544 hr.1
    obtain ⟨a', b', ha', hb', hab'⟩ := w814544 hr.2
    exact mem_iUnion.2 ⟨⟨(a, a', b, b'), by exact_mod_cast hab, by exact_mod_cast hab'⟩,
      by simp [w098123, Prod.le_def, ha, ha', hb, hb']⟩
  · obtain ⟨⟨a, a', b, b'⟩, hab, hab'⟩ := j
    simp only [v394629, w755301]
    exact le_inf ((inf_le_inf inf_le_left inf_le_left).trans
        ((w570824 y z _ _).trans ((y ⊞₂ z).anti (by exact_mod_cast hab.le))))
      ((inf_le_inf inf_le_right inf_le_right).trans
        ((w570824 y' z' _ _).trans ((y' ⊞₂ z').anti (by exact_mod_cast hab'.le))))

theorem w504877 (c c' : ℝ) :
    ((w663959 y y').prod (w663959 z z')).real ((fun r => r.1 + r.2) ⁻¹' (Ioi c ×ˢ univ ∪ univ ×ˢ Ioi c')) ≤
      val ((y ⊞₂ z).step c ⊔ (y' ⊞₂ z').step c') := by
  refine (measureReal_mono ?_).trans (h.w463337 hy hz hy' hz'
    (J := {r : ℚ × ℚ // c < r.1 + r.2} ⊕ {r : ℚ × ℚ // c' < r.1 + r.2})
    (Sum.elim (fun r => (((r.1.1 : ℝ) : WithBot ℝ), ⊥)) fun r => (⊥, ((r.1.1 : ℝ) : WithBot ℝ)))
    (Sum.elim (fun r => (((r.1.2 : ℝ) : WithBot ℝ), ⊥)) fun r => (⊥, ((r.1.2 : ℝ) : WithBot ℝ)))
    fun j => ?_)
  · intro r hr
    simp at hr
    rcases hr with hr | hr
    · obtain ⟨a, b, ha, hb, hab⟩ := w814544 hr
      exact mem_iUnion.2 ⟨.inl ⟨(a, b), by exact_mod_cast hab⟩, by simp [w098123, ha, hb]⟩
    · obtain ⟨a, b, ha, hb, hab⟩ := w814544 hr
      exact mem_iUnion.2 ⟨.inr ⟨(a, b), by exact_mod_cast hab⟩, by simp [w098123, ha, hb]⟩
  · rcases j with ⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩
    · simp [v394629]
      exact le_sup_of_le_left ((w570824 y z _ _).trans
          ((y ⊞₂ z).anti (by exact_mod_cast hab.le)))
    · simp [v394629]
      exact le_sup_of_le_right ((w570824 y' z' _ _).trans
          ((y' ⊞₂ z').anti (by exact_mod_cast hab.le)))

theorem w693026 : w663959 (y ⊞₂ z) (y' ⊞₂ z') = ((w663959 y y').prod (w663959 z z')).map fun r => r.1 + r.2 := by
  have hS : Measurable fun r : (ℝ × ℝ) × (ℝ × ℝ) => r.1 + r.2 := by fun_prop
  have hA : Measurable fun r : ℝ × ℝ => r.1 + r.2 := by fun_prop
  refine w624217 ?_ ?_ (fun c c' => ?_) fun c c' => ?_
  · rw [Measure.map_map measurable_fst hS, w687610, w773403, h.w173550 hy hz,
        ← w687610 y y',
      ← w687610 z z', Measure.map_prod_map _ _ measurable_fst measurable_fst,
      Measure.map_map hA (measurable_fst.prodMap measurable_fst)]
    rfl
  · rw [Measure.map_map measurable_snd hS, w362420, w773403, h.w173550 hy' hz',
        ← w362420 y y',
      ← w362420 z z', Measure.map_prod_map _ _ measurable_snd measurable_snd,
      Measure.map_map hA (measurable_snd.prodMap measurable_snd)]
    rfl
  · rw [map_measureReal_apply hS (measurableSet_Ioi.prod measurableSet_Ioi), w076839]
    exact h.w209354 hy hz hy' hz' c c'
  · rw [map_measureReal_apply hS ((measurableSet_Ioi.prod MeasurableSet.univ).union
      (MeasurableSet.univ.prod measurableSet_Ioi)), w290474]
    exact h.w504877 hy hz hy' hz' c c'

theorem w274476 (hm : v296260 L = 1) (h0 : y.v463997 = y'.v463997) :
    dist (y ⊞₂ z) (y' ⊞₂ z') ^ 2 = dist y y' ^ 2 + dist z z' ^ 2 := by
  have one (x x' : w560912 L) : Integrable (fun p : ℝ × ℝ => p.1 - p.2) (w663959 x x') :=
    ((w317781 x x').sub (w039952 x x')).integrable one_le_two
  have sq (x x' : w560912 L) : Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) (w663959 x x') :=
    ((w317781 x x').sub (w039952 x x')).integrable_sq
  have e (x : w560912 L) (g : ℝ × ℝ → ℝ) (hg : Measurable g) (hx : (w663959 y y').map g = x.v008408) :
      ∫ p, g p ∂w663959 y y' = x.v463997 := by
    rw [w560912.v463997, ← hx, integral_map (f := fun a : ℝ => a) hg.aemeasurable
      continuous_id.aestronglyMeasurable]
  have zero : ∫ p : ℝ × ℝ, p.1 - p.2 ∂w663959 y y' = 0 := by
    rw [integral_sub ((w317781 y y').integrable one_le_two) ((w039952 y y').integrable one_le_two),
      e y _ measurable_fst (w687610 y y'), e y' _ measurable_snd (w362420 y y'), h0, sub_self]
  simp only [w560912.w375710]
  rw [h.w693026 hy hz hy' hz', integral_map (by fun_prop) (by fun_prop)]
  simp_rw [Prod.fst_add, Prod.snd_add, add_sub_add_comm, add_sq', mul_assoc]
  rw [integral_add ?_ (((one y y').mul_prod (one z z')).const_mul 2),
    integral_add ((sq y y').comp_fst _) ((sq z z').comp_snd _),
    integral_const_mul, integral_prod_mul (fun p : ℝ × ℝ => p.1 - p.2) (fun p : ℝ × ℝ => p.1 - p.2), zero,
    integral_fun_fst (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2), integral_fun_snd (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2),
    w650176, w650176, hm]
  · simp
  · exact ((sq y y').comp_fst _).add ((sq z z').comp_snd _)
end w304782

end w357961
