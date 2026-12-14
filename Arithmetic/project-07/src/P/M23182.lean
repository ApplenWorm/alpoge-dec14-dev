module

public import P.M73108
public import P.M77897

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 w919496 w560912

theorem w376950 {X : Type*} [MeasurableSpace X] {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {C : ℕ → Set X} (anti : Antitone C) (w766448 : ∀ n, MeasurableSet (C n)) {D : Set X}
    (h : ∀ n, ν.real D ≤ μ.real (C n)) : ν.real D ≤ μ.real (⋂ n, C n) :=
  ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iInter_atTop (fun n => (w766448 n).nullMeasurableSet) anti ⟨0, measure_ne_top _ _⟩)) h

theorem w725051 {X J : Type*} [MeasurableSpace X] [Countable J] {μ : Measure X}
    [IsFiniteMeasure μ] {A : J → Set X} {c : ℝ} (h : ∀ s : Finset J, μ.real (⋃ j ∈ s, A j) ≤ c) :
    μ.real (⋃ j, A j) ≤ c := by
  have mono : Monotone fun s : Finset J => ⋃ j ∈ s, A j := fun s t hst => biUnion_subset_biUnion_left hst
  rw [iUnion_eq_iUnion_finset]
  exact le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop mono)) h

theorem w624217 {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (fst : μ.map Prod.fst = ν.map Prod.fst) (snd : μ.map Prod.snd = ν.map Prod.snd)
    (hi : ∀ c c', ν.real (Ioi c ×ˢ Ioi c') ≤ μ.real (Ici c ×ˢ Ici c'))
    (hs : ∀ c c', ν.real (Ioi c ×ˢ univ ∪ univ ×ˢ Ioi c') ≤ μ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c')) : μ = ν := by
  refine w547726 fun c c' => ?_
  let ε : ℕ → ℝ := fun n => 1 / (n + 1)
  have pos : ∀ n, 0 < ε n := fun n => Nat.one_div_pos_of_nat
  have anti : ∀ a, Antitone fun n => Ici (a - ε n) := fun a m n hmn =>
    Ici_subset_Ici.2 (sub_le_sub_left (Nat.one_div_le_one_div hmn) a)
  have sub : ∀ a n, Ici a ⊆ Ioi (a - ε n) := fun a n => Ici_subset_Ioi.2 (sub_lt_self a (pos n))
  have small : ∀ {a a' b b' : ℝ}, b < a → b' < a' → ∃ n, b < a - ε n ∧ b' < a' - ε n := fun h h' => by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (sub_pos.2 h) (sub_pos.2 h'))
    exact ⟨n, lt_sub_comm.1 (hn.trans_le (min_le_left _ _)), lt_sub_comm.1 (hn.trans_le (min_le_right _ _))⟩
  have lim : ∀ {a b : ℝ}, (∀ n, a - ε n ≤ b) → a ≤ b := fun h => not_lt.1 fun l =>
    (small l l).elim fun n hn => hn.1.not_ge (h n)
  have inter : ν.real (Ici c ×ˢ Ici c') ≤ μ.real (Ici c ×ˢ Ici c') :=
    (w376950 (C := fun n => Ici (c - ε n) ×ˢ Ici (c' - ε n))
      (fun m n hmn => prod_mono (anti c hmn) (anti c' hmn)) (fun n => measurableSet_Ici.prod measurableSet_Ici)
      fun n => (measureReal_mono (prod_mono (sub c n) (sub c' n))).trans (hi _ _)).trans
    (measureReal_mono fun p hp => ⟨lim fun n => (mem_iInter.1 hp n).1, lim fun n => (mem_iInter.1 hp n).2⟩)
  have union : ν.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') ≤ μ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') := by
    refine (w376950 (C := fun n => Ici (c - ε n) ×ˢ univ ∪ univ ×ˢ Ici (c' - ε n))
      (fun m n hmn => union_subset_union (prod_mono (anti c hmn) le_rfl) (prod_mono le_rfl (anti c' hmn)))
      (fun n => (measurableSet_Ici.prod .univ).union (MeasurableSet.univ.prod measurableSet_Ici))
      fun n => (measureReal_mono (union_subset_union (prod_mono (sub c n) le_rfl)
        (prod_mono le_rfl (sub c' n)))).trans (hs _ _)).trans (measureReal_mono fun p hp => ?_)
    by_contra hn
    simp only [mem_union, mem_prod, mem_Ici, mem_univ, and_true, true_and, not_or, not_le, mem_iInter] at hn hp
    obtain ⟨n, h₁, h₂⟩ := small hn.1 hn.2
    exact (hp n).elim h₁.not_ge h₂.not_ge
  have w391512 : ∀ (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ],
      ρ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') + ρ.real (Ici c ×ˢ Ici c') =
        (ρ.map Prod.fst).real (Ici c) + (ρ.map Prod.snd).real (Ici c') := fun ρ _ => by
    rw [map_measureReal_apply measurable_fst measurableSet_Ici, map_measureReal_apply measurable_snd measurableSet_Ici,
      ← prod_univ, ← univ_prod, ← measureReal_union_add_inter (MeasurableSet.univ.prod measurableSet_Ici),
      prod_inter_prod, inter_univ, univ_inter]
  have h₁ := w391512 μ
  have h₂ := w391512 ν
  rw [fst, snd] at h₁
  linarith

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
  refine (w088851 (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)) ?_).ge
  have h₁ := w391512 (U ⊓ V) (U' ⊓ V)
  rw [← inf_inf_distrib_right, h.mul _ hU _ hV, h.mul _ hU' _ hV, h.mul _ (𝒜.inf_mem hU hU') _ hV] at h₁
  rw [h.mul _ (𝒜.sup_mem hU hU') _ hV, eq_sub_of_add_eq h₁, eq_sub_of_add_eq (w391512 U U')]
  exact le_of_eq (by ring)

variable {y y' z z' : w560912 L} (hy : ∀ a, y.step a ∈ 𝒜) (hz : ∀ a, z.step a ∈ ℬ)
include hy hz

theorem w173550 : w663959 y z = y.v008408.prod z.v008408 :=
  w562734 y z fun a b => by rw [measureReal_prod_prod, w212221, w212221, h.mul _ (hy a) _ (hz b)]

variable (hy' : ∀ a, y'.step a ∈ 𝒜) (hz' : ∀ a, z'.step a ∈ ℬ)
include hy' hz'

theorem w744096 {J : Type*} (s : Finset J) {U V : J → L} {A B : J → Set (ℝ × ℝ)} (hU : ∀ j, v088177 y y' (U j) (A j))
    (hV : ∀ j, v088177 z z' (V j) (B j)) {W : L} (hW : ∀ j ∈ s, U j ⊓ V j ≤ W) {U₀ w571252 w915289 : L}
    {A₀ w912200 w139207 : Set (ℝ × ℝ)} (h₀ : v088177 y y' U₀ A₀) (hp : v088177 z z' w571252 w912200) (hm : v088177 z z' w915289 w139207)
    (w783065 : U₀ ⊓ w571252 ≤ W) :
    ((w663959 y y').prod (w663959 z z')).real ((A₀ ×ˢ univ ∪ ⋃ j ∈ s, A j ×ˢ B j) ∩ univ ×ˢ (w912200 \ w139207)) ≤
      rel (W ⊓ w571252) w915289 := by
  classical
  have w817848 : ∀ {U A}, v088177 y y' U A → U ∈ 𝒜 := fun k => k.v509008 h.bot h.top hy hy'
  have w108594 : ∀ {V B}, v088177 z z' V B → V ∈ ℬ := fun k => k.v509008 h.bot' h.top' hz hz'
  induction s using Finset.induction_on generalizing U₀ w571252 w915289 A₀ w912200 w139207 with
  | empty =>
    refine le_trans (le_of_eq ?_) (w473026 (le_inf w783065 inf_le_right) w915289)
    have split := measureReal_inter_add_sdiff (μ := w663959 z z') (s := w912200) hm.v481729 (measure_ne_top _ _)
    rw [rel, inf_assoc, h.mul _ (w817848 h₀) _ (w108594 hp), h.mul _ (w817848 h₀) _ (w108594 (hp.v467638 hm)), h₀.v994837,
      hp.v994837, (hp.v467638 hm).v994837, ← split]
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty, prod_inter_prod, inter_univ,
      univ_inter, measureReal_prod_prod]
    ring
  | insert j s _ ih =>
    have hW' : ∀ i ∈ s, U i ⊓ V i ≤ W := fun i hi => hW i (Finset.mem_insert_of_mem hi)
    have inside := ih hW' (h₀.v479243 (hU j)) (hp.v467638 (hV j)) hm
      ((h.v185881 (w817848 h₀) (w817848 (hU j)) (w108594 (hp.v467638 (hV j)))).trans (sup_le
        ((inf_le_inf_left _ inf_le_left).trans w783065)
        ((inf_le_inf_left _ inf_le_right).trans (hW j (Finset.mem_insert_self j s)))))
    have w820286 := ih hW' h₀ hp (hm.v479243 (hV j)) w783065
    have w853319 := w982858 (W ⊓ w571252) w915289 (V j)
    refine le_trans (le_trans (measureReal_mono ?_) (measureReal_union_le _ _)) ((add_le_add inside w820286).trans ?_)
    · rintro ⟨p, q⟩
      rw [Finset.set_biUnion_insert]
      simp only [mem_inter_iff, mem_union, mem_prod, mem_univ, Set.mem_sdiff, true_and, and_true]
      tauto
    · simp only [rel]
      rw [show W ⊓ (w571252 ⊓ V j) ⊓ w915289 = W ⊓ w571252 ⊓ (w915289 ⊓ V j) by ac_rfl, ← inf_assoc W w571252 (V j)]
      linarith

theorem w463337 {J : Type*} [Countable J] (p q : J → v363350) {W : L}
    (hW : ∀ j, v394629 y y' (p j) ⊓ v394629 z z' (q j) ≤ W) :
    ((w663959 y y').prod (w663959 z z')).real (⋃ j, w098123 (p j) ×ˢ w098123 (q j)) ≤ val W :=
  w725051 fun s => by
    have := h.w744096 hy hz hy' hz' s (fun j => .w744632 (p j)) (fun j => .w744632 (q j)) (fun j _ => hW j)
      .v906890 .top .v906890 (inf_le_left.trans bot_le)
    simpa [rel, w694147.val_bot] using this

theorem w209354 (c c' : ℝ) :
    ((w663959 y y').prod (w663959 z z')).real ((fun r => r.1 + r.2) ⁻¹' Ioi c ×ˢ Ioi c') ≤
      val ((y ⊞₂ z).step c ⊓ (y' ⊞₂ z').step c') := by
  refine le_trans (measureReal_mono fun r hr => ?_) (h.w463337 hy hz hy' hz' (J := ℚ × ℚ)
    (fun a => (((a.1 : ℝ) : WithBot ℝ), ((a.2 : ℝ) : WithBot ℝ)))
    (fun a => (((c - a.1 : ℝ) : WithBot ℝ), ((c' - a.2 : ℝ) : WithBot ℝ))) fun a => ?_)
  · obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 (show c < r.1.1 + r.2.1 from hr.1))
    obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 (show c' < r.1.2 + r.2.2 from hr.2))
    refine mem_iUnion.2 ⟨(a, b), ?_⟩
    simp only [w098123, w829325, mem_prod, mem_Ici]
    exact ⟨⟨ha'.le, hb'.le⟩, by linarith, by linarith⟩
  · simp only [v394629, w755301]
    rw [inf_inf_inf_comm]
    exact inf_le_inf (by simpa using w570824 y z a.1 (c - a.1))
      (by simpa using w570824 y' z' a.2 (c' - a.2))

theorem w504877 (c c' : ℝ) :
    ((w663959 y y').prod (w663959 z z')).real ((fun r => r.1 + r.2) ⁻¹' (Ioi c ×ˢ univ ∪ univ ×ˢ Ioi c')) ≤
      val ((y ⊞₂ z).step c ⊔ (y' ⊞₂ z').step c') := by
  refine le_trans (measureReal_mono fun r hr => ?_) (h.w463337 hy hz hy' hz' (J := ℚ ⊕ ℚ)
    (Sum.elim (fun a => (((a : ℝ) : WithBot ℝ), ⊥)) fun a => (⊥, ((a : ℝ) : WithBot ℝ)))
    (Sum.elim (fun a => (((c - a : ℝ) : WithBot ℝ), ⊥)) fun a => (⊥, ((c' - a : ℝ) : WithBot ℝ))) ?_)
  · rcases hr with hr | hr
    · obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 (show c < r.1.1 + r.2.1 from hr.1))
      refine mem_iUnion.2 ⟨.inl a, ?_⟩
      simp only [Sum.elim_inl, w098123, w829325, w865051, mem_prod, mem_Ici, mem_univ, and_true]
      exact ⟨ha'.le, by linarith⟩
    · obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 (show c' < r.1.2 + r.2.2 from hr.2))
      refine mem_iUnion.2 ⟨.inr a, ?_⟩
      simp only [Sum.elim_inr, w098123, w829325, w865051, mem_prod, mem_Ici, mem_univ, true_and]
      exact ⟨ha'.le, by linarith⟩
  · rintro (a | a)
    · exact le_sup_of_le_left (by simpa [v394629] using w570824 y z a (c - a))
    · exact le_sup_of_le_right (by simpa [v394629] using w570824 y' z' a (c' - a))

theorem w693026 : w663959 (y ⊞₂ z) (y' ⊞₂ z') = ((w663959 y y').prod (w663959 z z')).map fun r => r.1 + r.2 := by
  have add : Measurable fun r : (ℝ × ℝ) × ℝ × ℝ => r.1 + r.2 := measurable_add
  refine w624217 ?_ ?_ (fun c c' => ?_) fun c c' => ?_
  · rw [w687610, w773403, h.w173550 hy hz, ← w687610 y y', ← w687610 z z',
      Measure.map_prod_map _ _ measurable_fst measurable_fst,
      Measure.map_map measurable_add (measurable_fst.prodMap measurable_fst), Measure.map_map measurable_fst add]
    rfl
  · rw [w362420, w773403, h.w173550 hy' hz', ← w362420 y y', ← w362420 z z',
      Measure.map_prod_map _ _ measurable_snd measurable_snd,
      Measure.map_map measurable_add (measurable_snd.prodMap measurable_snd), Measure.map_map measurable_snd add]
    rfl
  · rw [map_measureReal_apply add (measurableSet_Ioi.prod measurableSet_Ioi), w076839]
    exact h.w209354 hy hz hy' hz' c c'
  · have shape := ((v088177.w744632 (x := y ⊞₂ z) (y := y' ⊞₂ z') (c, ⊥)).v479243 (.w744632 (⊥, c'))).v994837
    simp only [v394629, w098123, w755301, w686681, inf_top_eq, top_inf_eq, w829325, w865051] at shape
    rw [map_measureReal_apply add ((measurableSet_Ioi.prod .univ).union (MeasurableSet.univ.prod measurableSet_Ioi)),
      ← shape]
    exact h.w504877 hy hz hy' hz' c c'

theorem w274476 (hm : v296260 L = 1) (h0 : y.v463997 = y'.v463997) :
    dist (y ⊞₂ z) (y' ⊞₂ z') ^ 2 = dist y y' ^ 2 + dist z z' ^ 2 := by
  have w987722 : ∀ x x' : w560912 L, IsProbabilityMeasure (w663959 x x') := fun x x' =>
    isProbabilityMeasure_iff_real.2 (by rw [w650176, hm])
  have mem : ∀ x x' : w560912 L, MemLp (fun p : ℝ × ℝ => p.1 - p.2) 2 (w663959 x x') := fun x x' =>
    (w317781 x x').sub (w039952 x x')
  have zero : ∫ p, (p.1 - p.2) ∂w663959 y y' = 0 := by
    rw [integral_sub (w811940 y y') (w495244 y y'), ← w858248, ← w734201, h0, sub_self]
  have i₁ := (mem y y').integrable_sq.comp_fst (w663959 z z')
  have i₂ := (mem z z').integrable_sq.comp_snd (w663959 y y')
  have i₃ := (((mem y y').integrable one_le_two).mul_prod ((mem z z').integrable one_le_two)).const_mul 2
  rw [w375710, w375710, w375710, h.w693026 hy hz hy' hz', integral_map (by fun_prop) (by fun_prop)]
  calc _ = ∫ r, ((r.1.1 - r.1.2) ^ 2 + (r.2.1 - r.2.2) ^ 2 + 2 * ((r.1.1 - r.1.2) * (r.2.1 - r.2.2)))
        ∂(w663959 y y').prod (w663959 z z') :=
        integral_congr_ae (.of_forall fun r => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    _ = _ := by
      rw [integral_add (by exact i₁.add i₂) i₃, integral_add i₁ i₂, integral_const_mul,
        integral_prod_mul (fun p : ℝ × ℝ => p.1 - p.2) fun p : ℝ × ℝ => p.1 - p.2, zero,
        integral_fun_fst fun p : ℝ × ℝ => (p.1 - p.2) ^ 2, integral_fun_snd fun p : ℝ × ℝ => (p.1 - p.2) ^ 2]
      simp
end w304782

end w357961
