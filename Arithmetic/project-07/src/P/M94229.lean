module

public import P.M82246

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w960171

section Level
variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsFiniteMeasure P] {A : ℝ → Set X}
  {ρ : Measure ℝ} [IsFiniteMeasure ρ]

open Classical in
private def top (A : ℝ → Set X) (p : X) : EReal := ⨆ q : ℚ, if p ∈ A q then ((q : ℝ) : EReal) else ⊥

private theorem w127697 (hA : ∀ a, MeasurableSet (A a)) : Measurable (top A) :=
  Measurable.iSup fun q => Measurable.ite (hA q) measurable_const measurable_const

omit [MeasurableSpace X] in
private theorem w610165 {p : X} {q : ℚ} (h : p ∈ A q) : ((q : ℝ) : EReal) ≤ top A p :=
  le_iSup_of_le q (ite_eq_left h).ge

omit [MeasurableSpace X] in
private theorem w948866 {p : X} {a : ℝ} (h : (a : EReal) < top A p) : ∃ q : ℚ, a < q ∧ p ∈ A q := by
  obtain ⟨q, hq⟩ := lt_iSup_iff.1 h
  split_ifs at hq with hp
  exacts [⟨q, EReal.coe_lt_coe_iff.1 hq, hp⟩, absurd hq not_lt_bot]

private theorem w424546 (hA : ∀ a, MeasurableSet (A a)) (hρ : ∀ a, P.real (A a) = ρ.real (Ici a))
    (hu : P.real univ = ρ.real univ) : ∀ᵐ p ∂P, top A p ≠ ⊥ := by
  have null : P.real {p | top A p = ⊥} ≤ 0 := by
    have lim := (w576105 (ρ := ρ)).const_sub (ρ.real univ)
    rw [sub_self] at lim
    refine ge_of_tendsto' lim fun n => ?_
    rw [← hρ, ← hu, ← measureReal_compl (hA _)]
    refine measureReal_mono fun p hp hn => ?_
    have := w610165 (A := A) (q := -n) (by simpa using hn)
    rw [show top A p = ⊥ from hp] at this
    exact EReal.coe_ne_bot _ (le_bot_iff.1 this)
  simpa [ae_iff] using (measureReal_eq_zero_iff).1 (null.antisymm measureReal_nonneg)

omit [IsFiniteMeasure P] in
private theorem w458480 (anti : ∀ a b, a ≤ b → A b ≤ᵐ[P] A a) (a : ℝ) :
    ∀ᵐ p ∂P, (a : EReal) < top A p → p ∈ A a := by
  have all : ∀ᵐ p ∂P, ∀ q : ℚ, a < q → p ∈ A q → p ∈ A a :=
    ae_all_iff.2 fun q => eventually_imp_distrib_left.2 fun h => anti a q h.le
  filter_upwards [all] with p hp h
  obtain ⟨q, hq, mem⟩ := w948866 h
  exact hp q hq mem

private theorem w104098 (anti : ∀ a b, a ≤ b → A b ≤ᵐ[P] A a) (hρ : ∀ a, P.real (A a) = ρ.real (Ici a)) :
    ∀ᵐ p ∂P, top A p ≠ ⊤ := by
  have null : P.real {p | top A p = ⊤} ≤ 0 := by
    refine ge_of_tendsto' (w296224 (ρ := ρ)) fun n => ?_
    rw [← hρ]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [w458480 anti n] with p hp h
    exact hp (lt_of_lt_of_eq (EReal.coe_lt_top _) (Eq.symm h))
  simpa [ae_iff] using (measureReal_eq_zero_iff).1 (null.antisymm measureReal_nonneg)

theorem w247468 (hA : ∀ a, MeasurableSet (A a)) (anti : ∀ a b, a ≤ b → A b ≤ᵐ[P] A a)
    (hρ : ∀ a, P.real (A a) = ρ.real (Ici a)) (hu : P.real univ = ρ.real univ) :
    ∃ T : X → ℝ, Measurable T ∧ ∀ a, {p | a ≤ T p} =ᵐ[P] A a := by
  have w766448 : Measurable fun p => (top A p).toReal := (w127697 hA).ereal_toReal
  have real : ∀ᵐ p ∂P, ((top A p).toReal : EReal) = top A p := by
    filter_upwards [w424546 hA hρ hu, w104098 anti hρ] with p hb ht using EReal.coe_toReal ht hb
  refine ⟨_, w766448, fun a => (ae_eq_of_ae_subset_of_measure_ge ?_ ?_ (hA a).nullMeasurableSet
    (measure_ne_top _ _)).symm⟩
  · have all : ∀ᵐ p ∂P, ∀ q : ℚ, q < a → p ∈ A a → p ∈ A q :=
      ae_all_iff.2 fun q => eventually_imp_distrib_left.2 fun h => anti q a h.le
    filter_upwards [all, real] with p hp e mem
    refine le_of_forall_lt_imp_le_of_dense fun b hb => ?_
    obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn hb
    exact h₁.le.trans (EReal.coe_le_coe_iff.1 ((w610165 (hp q h₂ mem)).trans e.ge))
  · refine (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
    change P.real _ ≤ P.real _
    rw [hρ]
    refine ge_of_tendsto' (w088697 a) fun n => ?_
    rw [← hρ]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [w458480 anti (a - 1 / (n + 1)), real] with p hp e h
    refine hp (lt_of_lt_of_eq (EReal.coe_lt_coe_iff.2 ?_) e)
    exact (sub_lt_self a Nat.one_div_pos_of_nat).trans_le h
end Level

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]

private def v586620 (m ν : Measure Ω) : Set (Ω × ℝ) := {p | ENNReal.ofReal p.2 < m.rnDeriv ν p.1}

omit [IsFiniteMeasure ν] in
private theorem w555414 (m : Measure Ω) : MeasurableSet (v586620 m ν) :=
  measurableSet_lt (by fun_prop) (by fun_prop)

private theorem w405734 {r : ℝ≥0∞} (hr : r ≤ 1) :
    volume.restrict (Ioo (0 : ℝ) 1) {u | ENNReal.ofReal u < r} = r := by
  lift r to ℝ≥0 using (hr.trans_lt ENNReal.one_lt_top).ne
  have e : {u | ENNReal.ofReal u < r} ∩ Ioo (0 : ℝ) 1 = Ioo 0 (r : ℝ) := by
    ext u
    have hr' : (r : ℝ) ≤ 1 := by exact_mod_cast hr
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo]
    constructor
    · exact fun h => ⟨h.2.1, (ENNReal.ofReal_lt_coe_iff h.2.1.le).1 h.1⟩
    · exact fun h => ⟨(ENNReal.ofReal_lt_coe_iff h.1.le).2 h.2, h.1, h.2.trans_le hr'⟩
  rw [Measure.restrict_apply' measurableSet_Ioo, e]
  simp

private theorem w092184 {m : Measure Ω} (h : m ≤ ν) {E : Set Ω} (hE : MeasurableSet E) :
    ν.prod (volume.restrict (Ioo (0 : ℝ) 1)) (Prod.fst ⁻¹' E ∩ v586620 m ν) = m E := by
  have := isFiniteMeasure_of_le ν h
  rw [Measure.prod_apply ((measurable_fst hE).inter (w555414 m)),
    ← Measure.setLIntegral_rnDeriv (Measure.absolutelyContinuous_of_le h), ← lintegral_indicator hE]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_le_one_of_le h] with ω hω
  by_cases hE : ω ∈ E
  · rw [indicator_of_mem hE, ← w405734 hω]
    congr 1
    ext u
    simp [v586620, hE]
  · rw [indicator_of_notMem hE, preimage_inter]
    exact measure_mono_null (t := ∅) (fun u hu => hE hu.1) measure_empty

theorem w586379 {m : ℝ → Measure Ω} (hle : ∀ a, m a ≤ ν) (anti : Antitone m) {ρ : Measure ℝ}
    [IsFiniteMeasure ρ] (hρ : ∀ a, (m a).real univ = ρ.real (Ici a)) (hu : ν.real univ = ρ.real univ) :
    ∃ μ : Measure (Ω × ℝ), μ.map Prod.fst = ν ∧ ∀ E a, MeasurableSet E → μ (E ×ˢ Ici a) = m a E := by
  have : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  have := fun a => isFiniteMeasure_of_le ν (hle a)
  set P := ν.prod (volume.restrict (Ioo (0 : ℝ) 1))
  have fst : P.map Prod.fst = ν := by simp [P]
  have mono : ∀ a b, a ≤ b → v586620 (m b) ν ≤ᵐ[P] v586620 (m a) ν := fun a b h => by
    have le : (m b).rnDeriv ν ≤ᵐ[ν] (m a).rnDeriv ν :=
      ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _) fun s _ _ => by
        rw [Measure.setLIntegral_rnDeriv (Measure.absolutelyContinuous_of_le (hle a)),
          Measure.setLIntegral_rnDeriv (Measure.absolutelyContinuous_of_le (hle b))]
        exact anti h s
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae le] with p hp mem using lt_of_lt_of_le mem hp
  obtain ⟨T, hT, level⟩ := w247468 (P := P) (fun a => w555414 (m a)) mono
    (fun a => by rw [← hρ, Measure.real, Measure.real, ← w092184 (hle a) .univ]; simp [P])
    (by rw [← hu, ← fst, map_measureReal_apply measurable_fst .univ, preimage_univ])
  have pair : Measurable fun p : Ω × ℝ => (p.1, T p) := measurable_fst.prodMk hT
  refine ⟨P.map fun p => (p.1, T p), ?_, fun E a hE => ?_⟩
  · rw [Measure.map_map measurable_fst pair]
    exact fst
  · rw [Measure.map_apply pair (hE.prod measurableSet_Ici), ← w092184 (hle a) hE]
    exact measure_congr (ae_eq_set_inter (ae_eq_refl _) (level a))

omit [IsFiniteMeasure ν] in
theorem w118496 {μ : Measure (Ω × ℝ)} {g : Ω → ℝ} (hg : Measurable g) {b δ : ℝ} (hδ : 0 < δ)
    (h : ∀ s E, MeasurableSet E → (∀ ω ∈ E, s ≤ g ω) → μ (E ×ˢ Ici (b - s)) ≤ ν E) {E : Set Ω}
    (hE : MeasurableSet E) : μ {p | p.1 ∈ E ∧ b + δ ≤ p.2 + g p.1} ≤ ν E := by
  let slice : ℤ → Set Ω := fun k => E ∩ (fun ω => ⌊g ω / δ⌋) ⁻¹' {k}
  have w766448 : ∀ k, MeasurableSet (slice k) := fun k =>
    hE.inter ((hg.div_const δ).floor (measurableSet_singleton k))
  have w821279 : Pairwise (Function.onFun Disjoint slice) := fun k l w794563 =>
    disjoint_left.2 fun ω hk hl => w794563 (hk.2.symm.trans hl.2)
  have cover : ⋃ k, slice k = E :=
    Subset.antisymm (iUnion_subset fun _ => inter_subset_left) fun ω hω => mem_iUnion.2 ⟨_, hω, rfl⟩
  calc μ {p | p.1 ∈ E ∧ b + δ ≤ p.2 + g p.1} ≤ μ (⋃ k : ℤ, slice k ×ˢ Ici (b - k * δ)) := by
        refine measure_mono fun p hp => mem_iUnion.2 ⟨⌊g p.1 / δ⌋, ⟨hp.1, rfl⟩, ?_⟩
        have := (div_lt_iff₀ hδ).1 (Int.lt_floor_add_one (g p.1 / δ))
        simp only [mem_Ici]
        linarith [hp.2]
    _ ≤ ∑' k, ν (slice k) := by
        refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun k => h _ _ (w766448 k) fun ω hω => ?_)
        rw [← show ⌊g ω / δ⌋ = k from hω.2]
        exact (le_div_iff₀ hδ).1 (Int.floor_le _)
    _ = ν E := by rw [← measure_iUnion w821279 w766448, cover]

end w357961.w960171
