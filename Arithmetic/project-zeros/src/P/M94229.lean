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
private def top (A : ℝ → Set X) (p : X) : EReal :=
  ⨆ q : ℚ, if p ∈ A q then ((q : ℝ) : EReal) else ⊥

private theorem w127697 (hA : ∀ a, MeasurableSet (A a)) : Measurable (top A) :=
  Measurable.iSup fun q => Measurable.ite (hA q) measurable_const measurable_const

omit [MeasurableSpace X] in
private theorem w610165 {p : X} {q : ℚ} (h : p ∈ A q) : ((q : ℝ) : EReal) ≤ top A p :=
  le_iSup_of_le q (by simp [h])

omit [MeasurableSpace X] in
private theorem w948866 {p : X} {a : ℝ} (h : (a : EReal) < top A p) :
    ∃ q : ℚ, a < q ∧ p ∈ A q := by
  obtain ⟨q, hq⟩ := lt_iSup_iff.1 h
  by_cases hp : p ∈ A q <;> simp [hp] at hq
  exact ⟨q, hq, hp⟩

private theorem w424546 (hA : ∀ a, MeasurableSet (A a))
    (hρ : ∀ a, P.real (A a) = ρ.real (Ici a)) (hu : P.real univ = ρ.real univ) :
    ∀ᵐ p ∂P, top A p ≠ ⊥ := by
  have hU : P.real (⋃ n : ℕ, A (-(n : ℝ)))ᶜ = 0 := by
    have ht := (w576105 (ρ := ρ)).const_sub (P.real univ)
    rw [← hu, sub_self] at ht
    refine le_antisymm (ge_of_tendsto' ht fun n => ?_) measureReal_nonneg
    rw [← hρ, ← measureReal_compl (hA _)]
    exact measureReal_mono (compl_subset_compl.2 (subset_iUnion (fun n : ℕ => A (-(n : ℝ))) n))
  filter_upwards [ae_iff.2 ((measureReal_eq_zero_iff).1 hU)] with p hp
  obtain ⟨n, hn⟩ := mem_iUnion.1 hp
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (w610165 (q := -n) (by simpa using hn))

omit [IsFiniteMeasure P] in
private theorem w458480 (anti : ∀ a b, a ≤ b → A b ≤ᵐ[P] A a) (a : ℝ) :
    ∀ᵐ p ∂P, (a : EReal) < top A p → p ∈ A a := by
  have : ∀ᵐ p ∂P, ∀ q : {q : ℚ // a < q}, p ∈ A q → p ∈ A a :=
    ae_all_iff.2 fun q => anti a q q.2.le
  filter_upwards [this] with p hp h
  obtain ⟨q, hq, hm⟩ := w948866 h
  exact hp ⟨q, hq⟩ hm

private theorem w104098 (anti : ∀ a b, a ≤ b → A b ≤ᵐ[P] A a)
    (hρ : ∀ a, P.real (A a) = ρ.real (Ici a)) : ∀ᵐ p ∂P, top A p ≠ ⊤ := by
  have h1 : ∀ᵐ p ∂P, ∀ n : ℕ, ((n : ℝ) : EReal) < top A p → p ∈ A n :=
    ae_all_iff.2 fun n => w458480 anti n
  have h0 : P.real (⋂ n : ℕ, A n) = 0 := by
    refine le_antisymm (ge_of_tendsto' (w296224 (ρ := ρ)) fun n => ?_)
      measureReal_nonneg
    rw [← hρ]
    exact measureReal_mono (iInter_subset _ n)
  have h2 := measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 h0)
  filter_upwards [h1, h2] with p hp hn ht
  exact hn (mem_iInter.2 fun n => hp n (by rw [ht]; exact EReal.coe_lt_top _))

theorem w247468 (hA : ∀ a, MeasurableSet (A a)) (anti : ∀ a b, a ≤ b → A b ≤ᵐ[P] A a)
    (hρ : ∀ a, P.real (A a) = ρ.real (Ici a)) (hu : P.real univ = ρ.real univ) :
    ∃ T : X → ℝ, Measurable T ∧ ∀ a, {p | a ≤ T p} =ᵐ[P] A a := by
  refine ⟨fun p => (top A p).toReal, (w127697 hA).ereal_toReal, fun a => ?_⟩
  have hfin : ∀ᵐ p ∂P, top A p = ((top A p).toReal : EReal) := by
    filter_upwards [w424546 hA hρ hu, w104098 anti hρ] with p h1 h2
    exact (EReal.coe_toReal h2 h1).symm
  have w255330 : A a ≤ᵐ[P] {p | a ≤ (top A p).toReal} := by
    have : ∀ᵐ p ∂P, ∀ q : {q : ℚ // (q : ℝ) < a}, p ∈ A a → p ∈ A q :=
      ae_all_iff.2 fun q => anti q a q.2.le
    filter_upwards [this, hfin] with p hp hf hpa
    rw [← EReal.coe_le_coe_iff, ← hf]
    by_contra hlt
    obtain ⟨q, w094685, w423175⟩ := EReal.exists_rat_btwn_of_lt (not_le.1 hlt)
    exact w094685.not_ge (w610165 (hp ⟨q, EReal.coe_lt_coe_iff.1 w423175⟩ hpa))
  have hle : P.real {p | a ≤ (top A p).toReal} ≤ P.real (A a) := by
    rw [hρ a]
    refine ge_of_tendsto' (w088697 (ρ := ρ) a) fun n => ?_
    rw [← hρ]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [w458480 anti (a - 1 / (n + 1)), hfin] with p hp hf hpa
    exact hp (by rw [hf]; exact_mod_cast (sub_lt_self a Nat.one_div_pos_of_nat).trans_le hpa)
  exact (ae_eq_of_ae_subset_of_measure_ge w255330
    ((ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 hle)
    (hA a).nullMeasurableSet (measure_ne_top _ _)).symm
end Level

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]

private def v586620 (m ν : Measure Ω) : Set (Ω × ℝ) := {p | ENNReal.ofReal p.2 < m.rnDeriv ν p.1}

omit [IsFiniteMeasure ν] in
private theorem w555414 (m : Measure Ω) : MeasurableSet (v586620 m ν) :=
  measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
    ((m.measurable_rnDeriv ν).comp measurable_fst)

private theorem w405734 {r : ℝ≥0∞} (hr : r ≤ 1) :
    volume ({u | ENNReal.ofReal u < r} ∩ Ioo (0 : ℝ) 1) = r := by
  have hr' : r ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hr
  have h1 : r.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hr
  have hs : {u : ℝ | ENNReal.ofReal u < r} ∩ Ioo 0 1 = Ioo 0 r.toReal := by
    ext u
    have := @ENNReal.ofReal_lt_iff_lt_toReal u r
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo]
    grind
  rw [hs, Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal hr']

private theorem w092184 {m : Measure Ω} (h : m ≤ ν) {E : Set Ω} (hE : MeasurableSet E) :
    ν.prod (volume.restrict (Ioo (0 : ℝ) 1)) (Prod.fst ⁻¹' E ∩ v586620 m ν) = m E := by
  have := isFiniteMeasure_of_le ν h
  rw [Measure.prod_apply ((measurable_fst hE).inter (w555414 m)),
    ← Measure.setLIntegral_rnDeriv (Measure.absolutelyContinuous_of_le h) E,
    ← lintegral_indicator hE]
  refine lintegral_congr_ae ((Measure.rnDeriv_le_one_of_le h).mono fun ω hω => ?_)
  by_cases w180174 : ω ∈ E <;> simp [v586620, w180174, preimage, w405734 hω]

theorem w586379 {m : ℝ → Measure Ω} (hle : ∀ a, m a ≤ ν) (anti : Antitone m)
    {ρ : Measure ℝ} [IsFiniteMeasure ρ] (hρ : ∀ a, (m a).real univ = ρ.real (Ici a))
    (hu : ν.real univ = ρ.real univ) :
    ∃ μ : Measure (Ω × ℝ), μ.map Prod.fst = ν ∧
      ∀ E a, MeasurableSet E → μ (E ×ˢ Ici a) = m a E := by
  have hmono : ∀ a b, a ≤ b → (m b).rnDeriv ν ≤ᵐ[ν] (m a).rnDeriv ν := fun a b hab => by
    have := isFiniteMeasure_of_le ν (hle a)
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite ((m b).measurable_rnDeriv ν)
      fun s _ _ => ?_
    rw [Measure.setLIntegral_rnDeriv (Measure.absolutelyContinuous_of_le (hle a))]
    exact (Measure.setLIntegral_rnDeriv_le s).trans (Measure.le_iff'.1 (anti hab) s)
  obtain ⟨T, hT, w146135⟩ := w247468 (P := ν.prod (volume.restrict (Ioo (0 : ℝ) 1)))
    (A := fun a => v586620 (m a) ν) (ρ := ρ) (fun a => w555414 _)
    (fun a b hab => (Measure.quasiMeasurePreserving_fst.ae (hmono a b hab)).mono
      fun p hp (hq : ENNReal.ofReal p.2 < (m b).rnDeriv ν p.1) => (lt_of_lt_of_le hq hp : _))
    (fun a => by
      rw [← hρ]
      simpa [measureReal_def] using congrArg ENNReal.toReal (w092184 (hle a) .univ))
    (by simp [← hu, measureReal_def, ← univ_prod_univ, Measure.prod_prod, Real.volume_Ioo])
  have hg : Measurable fun p : Ω × ℝ => (p.1, T p) := measurable_fst.prodMk hT
  refine ⟨(ν.prod (volume.restrict (Ioo (0 : ℝ) 1))).map fun p => (p.1, T p), ?_,
    fun E a hE => ?_⟩
  · rw [Measure.map_map measurable_fst hg]
    simp [Function.comp_def, Real.volume_Ioo]
  · rw [Measure.map_apply hg (hE.prod measurableSet_Ici)]
    exact (measure_congr (ae_eq_set_inter (ae_eq_refl _) (w146135 a))).trans (w092184 (hle a) hE)

omit [IsFiniteMeasure ν] in
theorem w118496 {μ : Measure (Ω × ℝ)} {g : Ω → ℝ} (hg : Measurable g) {b δ : ℝ}
    (hδ : 0 < δ)
    (h : ∀ s E, MeasurableSet E → (∀ ω ∈ E, s ≤ g ω) → μ (E ×ˢ Ici (b - s)) ≤ ν E)
    {E : Set Ω} (hE : MeasurableSet E) : μ {p | p.1 ∈ E ∧ b + δ ≤ p.2 + g p.1} ≤ ν E := by
  set F : ℤ → Set Ω := fun k => E ∩ (g · / δ) ⁻¹' Ico (k : ℝ) (k + 1)
  have w115941 : ∀ k, MeasurableSet (F k) := fun k => hE.inter (hg.div_const δ measurableSet_Ico)
  have hd : Pairwise (Function.onFun Disjoint F) := fun k l w794563 =>
    ((pairwise_disjoint_Ico_intCast ℝ w794563).preimage _).mono inter_subset_right inter_subset_right
  have hcov : {p : Ω × ℝ | p.1 ∈ E ∧ b + δ ≤ p.2 + g p.1} ⊆
      ⋃ k : ℤ, F k ×ˢ Ici (b - k * δ) := by
    rintro ⟨ω, t⟩ ⟨hω, hb⟩
    have h2 := (div_lt_iff₀ hδ).1 (Int.lt_floor_add_one (g ω / δ))
    exact mem_iUnion.2
      ⟨⌊g ω / δ⌋, ⟨hω, Int.floor_le _, Int.lt_floor_add_one _⟩, mem_Ici.2 (by linarith)⟩
  calc μ {p | p.1 ∈ E ∧ b + δ ≤ p.2 + g p.1}
      ≤ μ (⋃ k : ℤ, F k ×ˢ Ici (b - k * δ)) := measure_mono hcov
    _ ≤ ∑' k : ℤ, μ (F k ×ˢ Ici (b - k * δ)) := measure_iUnion_le _
    _ ≤ ∑' k : ℤ, ν (F k) :=
      ENNReal.tsum_le_tsum fun k => h _ _ (w115941 k) fun ω hω => (le_div_iff₀ hδ).1 hω.2.1
    _ = ν (⋃ k : ℤ, F k) := (measure_iUnion hd w115941).symm
    _ ≤ ν E := measure_mono (iUnion_subset fun _ => inter_subset_left)

end w357961.w960171
