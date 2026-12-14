module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace w357961.w371586

theorem w199600 {F : ℝ → ℝ} {M : ℝ} (anti : Antitone F) (left : ∀ a, ContinuousWithinAt F (Iic a) a)
    (top : Tendsto F atTop (𝓝 0)) (bdd : ∀ a, F a ≤ M) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ ∀ a, μ.real (Ici a) = F a := by
  have nonneg : ∀ a, 0 ≤ F a := fun a => anti.le_of_tendsto top a
  let f : StieltjesFunction ℝ :=
    { toFun := fun t => F (-t)
      mono' := fun s t h => anti (neg_le_neg h)
      right_continuous' := fun t =>
        (left (-t)).comp continuous_neg.continuousWithinAt fun s hs => neg_le_neg hs }
  have : IsFiniteMeasure f.measure := f.isFiniteMeasure_of_forall_abs_le (C := M) fun t => by
    rw [abs_of_nonneg (nonneg (-t))]; exact bdd _
  refine ⟨f.measure.map Neg.neg, inferInstance, fun a => ?_⟩
  rw [map_measureReal_apply measurable_neg measurableSet_Ici, neg_preimage, neg_Ici, Measure.real,
    f.measure_Iic (top.comp tendsto_neg_atBot_atTop), sub_zero, ENNReal.toReal_ofReal (nonneg _)]
  exact congrArg F (neg_neg a)

theorem w247468 {Ω : Type*} [MeasurableSpace Ω] {E : ℚ → Set Ω} (hE : ∀ q, MeasurableSet (E q)) :
    ∃ Y : Ω → ℝ, Measurable Y ∧ ∀ ω, (∀ q q', q ≤ q' → ω ∈ E q' → ω ∈ E q) → (∃ q, ω ∈ E q) → (∃ q, ω ∉ E q) →
      ∀ q : ℚ, (ω ∈ E q → q ≤ Y ω) ∧ (q < Y ω → ω ∈ E q) := by
  classical
  let Z : Ω → EReal := fun ω => ⨆ q : ℚ, if ω ∈ E q then ((q : ℝ) : EReal) else ⊥
  have mZ : Measurable Z := Measurable.iSup fun q => Measurable.ite (hE q) measurable_const measurable_const
  refine ⟨fun ω => (Z ω).toReal, mZ.ereal_toReal, fun ω anti ⟨q₀, h₀⟩ ⟨q₁, h₁⟩ q => ?_⟩
  have low : ∀ q : ℚ, ω ∈ E q → ((q : ℝ) : EReal) ≤ Z ω := fun q hq => le_iSup_of_le q (by rw [ite_eq_left hq])
  have high : ∀ q : ℚ, ω ∉ E q → Z ω ≤ ((q : ℝ) : EReal) := fun q hq => iSup_le fun q' => by
    split_ifs with h
    · exact EReal.coe_le_coe_iff.2 (Rat.cast_le.2 (le_of_not_ge fun l => hq (anti _ _ l h)))
    · exact bot_le
  have real : ((Z ω).toReal : EReal) = Z ω := EReal.coe_toReal
    ((high q₁ h₁).trans_lt (EReal.coe_lt_top _)).ne ((EReal.bot_lt_coe _).trans_le (low q₀ h₀)).ne'
  refine ⟨fun hq => EReal.coe_le_coe_iff.1 (real ▸ low q hq), fun hq => by_contra fun h => ?_⟩
  exact hq.not_ge (EReal.coe_le_coe_iff.1 (real ▸ high q h))

def w405995 : Measure ℝ := volume.restrict (Ioo 0 1)

instance : IsFiniteMeasure w405995 := by unfold w405995; infer_instance

theorem w582248 {c : ℝ≥0∞} (hc : c ≤ 1) : w405995 {u | ENNReal.ofReal u < c} = c := by
  have fin : c ≠ ∞ := (hc.trans_lt ENNReal.one_lt_top).ne
  have le : c.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hc
  have e : {u | ENNReal.ofReal u < c} ∩ Ioo 0 1 = Ioo 0 c.toReal := by
    ext u
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo]
    exact ⟨fun h => ⟨h.2.1, (ENNReal.ofReal_lt_iff_lt_toReal h.2.1.le fin).1 h.1⟩,
      fun h => ⟨(ENNReal.ofReal_lt_iff_lt_toReal h.1.le fin).2 h.2, h.1, h.2.trans_le le⟩⟩
  rw [w405995, Measure.restrict_apply (measurableSet_lt (by fun_prop) measurable_const), e, Real.volume_Ioo, sub_zero,
    ENNReal.ofReal_toReal fin]

def v586620 (m μ : Measure ℝ) : Set (ℝ × ℝ) := {p | ENNReal.ofReal p.2 < m.rnDeriv μ p.1}

theorem w555414 (m μ : Measure ℝ) : MeasurableSet (v586620 m μ) :=
  measurableSet_lt (by fun_prop) ((m.measurable_rnDeriv μ).comp measurable_fst)

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem w340851 {m : Measure ℝ} (h : m ≤ μ) {A : Set ℝ} (hA : MeasurableSet A) :
    μ.prod w405995 (A ×ˢ univ ∩ v586620 m μ) = m A := by
  have := isFiniteMeasure_of_le μ h
  rw [Measure.prod_apply ((hA.prod .univ).inter (w555414 m μ)),
    ← Measure.setLIntegral_rnDeriv (Measure.absolutelyContinuous_of_le h) A, ← lintegral_indicator hA]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_le_one_of_le h] with a ha
  by_cases w772803 : a ∈ A
  · rw [indicator_of_mem w772803, ← w582248 ha]
    congr 1
    ext u
    simp [v586620, w772803]
  · rw [indicator_of_notMem w772803]
    simp [w772803, preimage]

theorem w251519 {m m' : Measure ℝ} (h : m ≤ m') (h' : m' ≤ μ) :
    ∀ᵐ p ∂μ.prod w405995, p ∈ v586620 m μ → p ∈ v586620 m' μ := by
  have := isFiniteMeasure_of_le μ h'
  have := isFiniteMeasure_of_le m' h
  have le : m.rnDeriv μ ≤ᵐ[μ] m'.rnDeriv μ :=
    ae_le_of_forall_setLIntegral_le_of_sigmaFinite (m.measurable_rnDeriv μ) fun s _ _ => by
      rw [Measure.setLIntegral_rnDeriv (Measure.absolutelyContinuous_of_le (h.trans h')),
        Measure.setLIntegral_rnDeriv (Measure.absolutelyContinuous_of_le h')]
      exact h s
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae le] with p hp hm using lt_of_lt_of_le hm hp

theorem w126647 {m : ℝ → Measure ℝ} (le : ∀ b, m b ≤ μ) (anti : Antitone m)
    (low : ∀ t, (∀ b, m b univ ≤ t) → μ univ ≤ t) (high : ∀ t, (∀ b, t ≤ m b univ) → t = 0) :
    ∃ ν : Measure (ℝ × ℝ), IsFiniteMeasure ν ∧ ∀ A, MeasurableSet A → ∀ b,
      m b A ≤ ν (A ×ˢ Ici b) ∧ ∀ c < b, ν (A ×ˢ Ici b) ≤ m c A := by
  set P := μ.prod w405995
  let E : ℚ → Set (ℝ × ℝ) := fun q => v586620 (m q) μ
  have w597002 : ∀ q, MeasurableSet (E q) := fun q => w555414 _ _
  have w218171 : ∀ q, P (E q) = m q univ := fun q => by simpa using w340851 (le q) .univ
  obtain ⟨Y, w117776, hY⟩ := w247468 w597002
  have dec : ∀ᵐ p ∂P, ∀ q q', q ≤ q' → p ∈ E q' → p ∈ E q := by
    simp only [ae_all_iff]
    exact fun q q' h => w251519 (anti (Rat.cast_le.2 h)) (le q)
  have some : ∀ᵐ p ∂P, ∃ q, p ∈ E q := by
    have full : P univ ≤ P (⋃ q, E q) := by
      have : P univ = μ univ := by simp [P, ← univ_prod_univ, w405995]
      refine this.le.trans (low _ fun b => ?_)
      obtain ⟨q, hq⟩ := exists_rat_lt b
      exact (anti hq.le univ).trans ((w218171 q).ge.trans (measure_mono (subset_iUnion E q)))
    have := (ae_eq_univ_iff_measure_eq (.iUnion fun q => (w597002 q).nullMeasurableSet)).2
      (le_antisymm (measure_mono (subset_univ _)) full)
    filter_upwards [this] with p hp using mem_iUnion.1 (hp.symm ▸ mem_univ p : p ∈ ⋃ q, E q)
  have none : ∀ᵐ p ∂P, ∃ q, p ∉ E q := by
    have null : P (⋂ q, E q) = 0 := high _ fun b => by
      obtain ⟨q, hq⟩ := exists_rat_gt b
      exact (measure_mono (iInter_subset E q)).trans ((w218171 q).le.trans (anti hq.le univ))
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 null] with p hp using by simpa using hp
  have good : ∀ᵐ p ∂P, ∀ q : ℚ, (p ∈ E q → q ≤ Y p) ∧ (q < Y p → p ∈ E q) := by
    filter_upwards [dec, some, none] with p h₁ h₂ h₃ using hY p h₁ h₂ h₃
  have w377402 : Measurable fun p : ℝ × ℝ => (p.1, Y p) := measurable_fst.prodMk w117776
  refine ⟨P.map fun p => (p.1, Y p), inferInstance, fun A hA b => ?_⟩
  rw [Measure.map_apply w377402 (hA.prod measurableSet_Ici)]
  constructor
  ·
    obtain ⟨u, mono, lt, lim⟩ := Real.exists_seq_rat_strictMono_tendsto b
    let S : ℕ → Set (ℝ × ℝ) := fun n => (fun p => (p.1, Y p)) ⁻¹' (A ×ˢ Ici (u n : ℝ))
    have inter : (fun p => (p.1, Y p)) ⁻¹' (A ×ˢ Ici b) = ⋂ n, S n := by
      ext p
      simp only [S, mem_preimage, mem_prod, mem_Ici, mem_iInter]
      exact ⟨fun h n => ⟨h.1, (lt n).le.trans h.2⟩, fun h => ⟨(h 0).1, le_of_tendsto' lim fun n => (h n).2⟩⟩
    have dec : Antitone S := fun i j h =>
      preimage_mono (prod_mono le_rfl (Ici_subset_Ici.2 (Rat.cast_le.2 (mono.monotone h))))
    rw [inter, dec.measure_iInter (fun n => (w377402 (hA.prod measurableSet_Ici)).nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩]
    refine le_iInf fun n => (anti (lt n).le A).trans ((w340851 (le _) hA).ge.trans (measure_mono_ae ?_))
    filter_upwards [good] with p hp h using ⟨h.1.1, (hp (u n)).1 h.2⟩
  · intro c hc
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hc
    refine le_trans (measure_mono_ae ?_) ((w340851 (le q) hA).le.trans (anti hq.le A))
    filter_upwards [good] with p hp h using ⟨⟨h.1, trivial⟩, (hp q).2 (hq'.trans_le h.2)⟩

end w357961.w371586
