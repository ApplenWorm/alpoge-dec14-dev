module

public import P.M02194
import P.M66599

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false

namespace w357961.w075803

theorem w208564 {α : Type} [MeasurableSpace α] {f : w131897 → α} (h : Loc f) : Measurable f := by
  obtain ⟨I, hI⟩ := h
  have : Nonempty α := ⟨f fun _ => 0⟩
  obtain ⟨g, rfl⟩ := dependsOn_iff_exists_comp.1 hI
  exact Measurable.of_discrete.comp (Measurable.of_eval fun n => measurable_pi_apply n.1)

private theorem w110413 (n : v642603) : Loc fun ω : w131897 => ω n :=
  ⟨{n}, fun _ _ h => h n (by simp)⟩

theorem w194019 (g : w354531) : Measurable (g.1 : w131897 → w131897) :=
  Measurable.of_eval fun n => w208564 ((w110413 n).w205776 g⁻¹)

theorem w376822 (g : w354531) : w682678.map g.1 = w682678 := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hl : Loc fun ω : w131897 => ω ∈ (s : Set v642603).pi t :=
    ⟨s, fun ω ω' h => propext (forall₂_congr fun n hn => by rw [h n hn])⟩
  have hm : MeasurableSet ((s : Set v642603).pi t) := MeasurableSet.pi s.countable_toSet fun n _ => ht n
  have h : w682678.real (g.1 ⁻¹' (s : Set v642603).pi t) = w682678.real ((s : Set v642603).pi t) := w080701.w428642 g⁻¹ hl
  rw [Measure.map_apply (w194019 g) hm,
    (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1 h]
  exact Measure.infinitePi_pi _ fun n _ => ht n

instance (z : ℝ) : IsProbabilityMeasure (w631431 z) := w594725.w113024 z

section w591753
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β]
theorem w859181 (p q : Measure α) : 0 ≤ w514042 p q := Real.iSup_nonneg fun _ => abs_nonneg _
theorem w215416 (p q : Measure α) : w514042 p q = w514042 q p := by simp only [w514042, abs_sub_comm]
@[simp] theorem w883264 (p : Measure α) : w514042 p p = 0 := by simp [w514042]
variable (p q r : Measure α) [IsProbabilityMeasure p] [IsProbabilityMeasure q] [IsProbabilityMeasure r]
theorem w432948 (A : Set α) : |p.real A - q.real A| ≤ w514042 p q := by
  refine le_ciSup (f := fun A : Set α => |p.real A - q.real A|) ⟨1, ?_⟩ A
  rintro _ ⟨A, rfl⟩
  have h₁ : p.real A ≤ 1 := measureReal_le_one
  have h₂ : q.real A ≤ 1 := measureReal_le_one
  have h₃ : 0 ≤ p.real A := measureReal_nonneg
  have h₄ : 0 ≤ q.real A := measureReal_nonneg
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
theorem w460993 : w514042 p r ≤ w514042 p q + w514042 q r :=
  ciSup_le fun A => (abs_sub_le _ _ _).trans (add_le_add (w432948 p q A) (w432948 q r A))
theorem w095889 (f : α → β) : w514042 (p.map f) (q.map f) ≤ w514042 p q := by
  refine ciSup_le fun A => ?_
  rw [map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete,
    map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete]
  exact w432948 p q _

private theorem w079283 (A : Set α) : p A ≤ q A + ENNReal.ofReal (w514042 p q) := by
  have h := (abs_sub_le_iff.1 (w432948 p q A)).1
  rw [sub_le_iff_le_add'] at h
  have h₂ := ENNReal.ofReal_le_ofReal h
  rwa [ENNReal.ofReal_add measureReal_nonneg (w859181 p q), ofReal_measureReal, ofReal_measureReal] at h₂

private theorem w706660 (p' q' : Measure β) [IsProbabilityMeasure p'] [IsProbabilityMeasure q']
    {A : Set (α × β)} (hA : MeasurableSet A) : (p.prod p').real A ≤ (q.prod q').real A + (w514042 p q + w514042 p' q') := by
  have h₁ : (p.prod p') A ≤ (q.prod p') A + ENNReal.ofReal (w514042 p q) := by
    rw [Measure.prod_apply_symm hA, Measure.prod_apply_symm hA]
    refine (lintegral_mono fun y => w079283 p q _).trans ?_
    rw [lintegral_add_right _ measurable_const]
    simp
  have h₂ : (q.prod p') A ≤ (q.prod q') A + ENNReal.ofReal (w514042 p' q') := by
    rw [Measure.prod_apply hA, Measure.prod_apply hA]
    refine (lintegral_mono fun x => w079283 p' q' _).trans ?_
    rw [lintegral_add_right _ measurable_const]
    simp
  have h₃ := ENNReal.toReal_mono (by finiteness) (h₁.trans (add_le_add h₂ le_rfl))
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_ofReal (w859181 _ _), ENNReal.toReal_ofReal (w859181 _ _)] at h₃
  simp only [measureReal_def]
  linarith

theorem w030967 [Countable β] (p' q' : Measure β) [IsProbabilityMeasure p'] [IsProbabilityMeasure q'] :
    w514042 (p.prod p') (q.prod q') ≤ w514042 p q + w514042 p' q' := by
  refine ciSup_le fun A => ?_
  have hA : MeasurableSet A := by
    have e : A = ⋃ y, ((fun x => (x, y)) ⁻¹' A) ×ˢ {y} := by
      ext ⟨x, y⟩
      simp
    rw [e]
    exact MeasurableSet.iUnion fun y => MeasurableSet.of_discrete.prod MeasurableSet.of_discrete
  have h₁ := w706660 p q p' q' hA
  have h₂ := w706660 q p q' p' hA
  rw [w215416 q p, w215416 q' p'] at h₂
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

theorem w721772 [Countable α] {σ : Type} [Fintype σ] (μ ν : σ → Measure α) [∀ a, IsProbabilityMeasure (μ a)]
    [∀ a, IsProbabilityMeasure (ν a)] : w514042 (Measure.pi μ) (Measure.pi ν) ≤ ∑ a, w514042 (μ a) (ν a) := by
  revert μ ν
  refine Fintype.induction_empty_option (P := fun σ _ => ∀ (μ ν : σ → Measure α) [∀ a, IsProbabilityMeasure (μ a)]
    [∀ a, IsProbabilityMeasure (ν a)], w514042 (Measure.pi μ) (Measure.pi ν) ≤ ∑ a, w514042 (μ a) (ν a)) ?_ ?_ ?_ σ
  · intro σ τ _ e ih μ ν _ _
    let : Fintype σ := Fintype.ofEquiv τ e.symm
    have h := w095889 (Measure.pi fun a => μ (e a)) (Measure.pi fun a => ν (e a))
      fun x b => x (e.symm.toEmbedding b)
    rw [w594725.w141586, w594725.w141586] at h
    simp only [Equiv.coe_toEmbedding, Equiv.apply_symm_apply] at h
    exact h.trans ((ih _ _).trans_eq (e.sum_comp fun b => w514042 (μ b) (ν b)))
  · intro μ ν _ _
    simp [Subsingleton.elim μ ν]
  · intro σ _ ih μ ν _ _
    have e : ∀ ρ : Option σ → Measure α, ρ = fun o => o.elim (ρ none) fun a => ρ (some a) :=
      fun ρ => funext fun o => by cases o <;> rfl
    have h := w095889 ((μ none).prod (Measure.pi fun a => μ (some a)))
      ((ν none).prod (Measure.pi fun a => ν (some a))) fun c (o : Option σ) => o.elim c.1 c.2
    rw [w594725.w072918, w594725.w072918, ← e, ← e] at h
    rw [Fintype.sum_option]
    exact h.trans ((w030967 _ _ _ _).trans (add_le_add le_rfl (ih _ _)))

theorem w634201 {f g : w131897 → α} (hf : Loc f) (hg : Loc g) :
    w514042 (w682678.map f) (w682678.map g) ≤ w682678.real {ω | f ω ≠ g ω} := by
  have key : ∀ (f g : w131897 → α) (A : Set α), w682678.real (f ⁻¹' A) ≤ w682678.real (g ⁻¹' A) + w682678.real {ω | f ω ≠ g ω} := by
    intro f g A
    refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
    by_cases h : f ω = g ω
    · exact Or.inl (show g ω ∈ A from h ▸ hω)
    · exact Or.inr h
  refine ciSup_le fun A => ?_
  rw [map_measureReal_apply (w208564 hf) MeasurableSet.of_discrete,
    map_measureReal_apply (w208564 hg) MeasurableSet.of_discrete]
  have h₁ := key f g A
  have h₂ := key g f A
  simp only [ne_comm (a := g _)] at h₂
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
end w591753

theorem w628370 {σ : Type} {Z : σ → w131897 → ℤ} (h : ∀ α, Loc (Z α)) : Measurable fun ω α => Z α ω :=
  Measurable.of_eval fun α => w208564 (h α)

theorem w102993 {σ : Type} [Fintype σ] (Z Z' : σ → w131897 → ℤ) :
    w682678.real {ω | (fun α => Z α ω) ≠ fun α => Z' α ω} ≤ ∑ α, w682678.real {ω | Z α ω ≠ Z' α ω} := by
  refine (measureReal_mono fun ω hω => ?_).trans (measureReal_iUnion_fintype_le _)
  exact Set.mem_iUnion.2 (Function.ne_iff.1 hω)

theorem w561115 {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β] [Countable α] [Countable β] {f : w131897 → α} {g : w131897 → β} (h : Indep f g) :
    ProbabilityTheory.IndepFun f g w682678 := by
  have hf := w208564 h.1
  have hg := w208564 h.2.1
  rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable]
  refine Measure.ext_of_singleton fun c => ?_
  rw [← measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _), ← Set.singleton_prod_singleton,
    measureReal_prod_prod, map_measureReal_apply (hf.prodMk hg) MeasurableSet.of_discrete,
    map_measureReal_apply hf MeasurableSet.of_discrete, map_measureReal_apply hg MeasurableSet.of_discrete]
  exact h.2.2 c.1 c.2

open Classical in
private theorem w930292 {τ : Type} [Fintype τ] {w : τ → ℝ} {E : w131897 → ∀ β, w594725.box (w β)} (hE : w369767 E) :
    w682678.map (fun ω β => (E ω β : ℤ)) = Measure.pi fun β => w631431 (w β) := by
  have hm : Measurable fun ω β => (E ω β : ℤ) := w208564 (hE.1.comp fun x β => (x β : ℤ))
  refine Measure.ext_of_singleton fun x => ?_
  rw [Measure.map_apply hm MeasurableSet.of_discrete, Measure.pi_singleton]
  simp only [w594725.w851286]
  by_cases hx : ∀ β, x β ∈ w594725.box (w β)
  · have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = {ω | E ω = fun β => ⟨x β, hx β⟩} := by
      ext ω
      simp [funext_iff, Subtype.ext_iff]
    have h : w682678.real {ω | E ω = fun β => ⟨x β, hx β⟩} = _ := hE.2 _
    rw [e, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.prod_ne_top fun β _ => by
      simp [hx β, Finset.ne_empty_of_mem (hx β)]), ← measureReal_def, h]
    simp [hx, ENNReal.toReal_prod]
  · obtain ⟨β, hβ⟩ := not_forall.1 hx
    have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hβ (congrFun hω β ▸ (E ω β).2)
    rw [e, measure_empty, Finset.prod_eq_zero (Finset.mem_univ β) (by simp [hβ])]

private theorem w057984 {σ τ : Type} [Fintype σ] [Fintype τ] {Z : w131897 → σ → ℤ} (h : Loc Z) (w : τ → ℝ) :
    ∃ W : τ → w131897 → ℤ, (∀ β, Loc (W β)) ∧ (w682678.map (fun ω β => W β ω) = Measure.pi fun β => w631431 (w β)) ∧
      ProbabilityTheory.IndepFun (fun ω β => W β ω) Z w682678 := by
  classical
  have : Nonempty (∀ β, w594725.box (w β)) := ⟨fun β => ⟨0, w594725.w839673 _⟩⟩
  obtain ⟨E, hE, hi⟩ := w080701.w264918 (∀ β, w594725.box (w β)) h
  refine ⟨fun β ω => E ω β, fun β => hE.1.comp fun x => (x β : ℤ), w930292 hE, w561115 ?_⟩
  exact hi.mono (fun ω ω' e => by simp only [e]) fun _ _ e => e

theorem w274642 {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] {f f' : w131897 → α} (h : Loc f)
    (h' : Loc f') : ∃ g : w354531, w682678.real {ω | w205776 g f ω ≠ f' ω} ≤ w514042 (w682678.map f) (w682678.map f') := by
  obtain ⟨I, hI⟩ := h.v908891 h'
  have d : DependsOn f (I : Set v642603) := fun _ _ e => congrArg Prod.fst (hI e)
  have d' : DependsOn f' (I : Set v642603) := fun _ _ e => congrArg Prod.snd (hI e)
  obtain ⟨g, -, hg⟩ := w080701.w872715 d d' (ε := w514042 (w682678.map f) (w682678.map f')) fun A => by
    have := w432948 (w682678.map f) (w682678.map f') A
    rw [map_measureReal_apply (w208564 h) MeasurableSet.of_discrete,
      map_measureReal_apply (w208564 h') MeasurableSet.of_discrete] at this
    exact (le_abs_self _).trans this
  exact ⟨g, hg⟩

namespace w913560
variable {R : w913560} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem w508728 : Tendsto R.J (R.U : Filter ℕ) atTop := R.w513829.mono_left R.hU
theorem v064218 {f : ℕ → ℝ} {C : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), |f i| ≤ C) :
    Tendsto f (R.U : Filter ℕ) (𝓝 (R.v054060 f)) := by
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds (R.U.map f)
    (le_principal_iff.2 (h.mono fun i hi => abs_le.1 hi))
  exact tendsto_nhds_limUnder ⟨x, hx⟩
theorem v999886 {f : ℕ → ℝ} {x : ℝ} (h : Tendsto f (R.U : Filter ℕ) (𝓝 x)) : R.v054060 f = x := h.limUnder_eq

private theorem w421759 {z : ℕ → ℝ} {c : ℝ} (h0 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z i ≤ c * R.J i) :
    Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.v115716 z)) ∧ 0 ≤ R.v115716 z ∧ R.v115716 z ≤ c := by
  have hb : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i / R.J i ∧ z i / R.J i ≤ c := by
    filter_upwards [h0, h1, w508728.eventually_gt_atTop 0] with i a b w513829
    exact ⟨div_nonneg a w513829.le, (div_le_iff₀ w513829).2 b⟩
  have ht : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.v115716 z)) :=
    v064218 (C := c) (hb.mono fun i hi => (abs_of_nonneg hi.1).trans_le hi.2)
  exact ⟨ht, ge_of_tendsto ht (hb.mono fun _ hi => hi.1), le_of_tendsto ht (hb.mono fun _ hi => hi.2)⟩

theorem w300071.v479103 {z} (h : R.w300071 z) : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i :=
  h.1.mono fun _ hi => (sq_nonneg _).trans hi
theorem w300071.v840176 {z} (h : R.w300071 z) : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.v115716 z)) :=
  (w421759 h.v479103 h.2.choose_spec.2).1
theorem w300071.w748896 {z} (h : R.w300071 z) : 0 ≤ R.v115716 z ∧ R.v115716 z < 2 :=
  ⟨(w421759 h.v479103 h.2.choose_spec.2).2.1,
    (w421759 h.v479103 h.2.choose_spec.2).2.2.trans_lt h.2.choose_spec.1⟩
theorem w341503 {z : ℕ → ℝ} {t : ℝ} (h0 : ∀ᶠ i in (R.U : Filter ℕ), R.w195082 i ≤ z i) (ht : t < 2)
    (h : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) : R.w300071 z ∧ R.v115716 z = t := by
  refine ⟨⟨h0, (t + 2) / 2, by linarith, ?_⟩, v999886 h⟩
  filter_upwards [h.eventually (gt_mem_nhds (show t < (t + 2) / 2 by linarith)), w508728.eventually_gt_atTop 0]
    with i hi w513829
  exact ((div_lt_iff₀ w513829).1 hi).le

private theorem v860484.v391777 {u : v998482} (h : R.v860484 u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in (R.U : Filter ℕ), (|u i| : ℝ) ≤ Real.exp (C * R.J i) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨|C|, abs_nonneg C, ?_⟩
  filter_upwards [hC, w508728.eventually_ge_atTop 0] with i hi w513829
  exact hi.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self C) w513829))

theorem v860484.w457222 {u : ℕ → ℕ} (h : R.v860484 (w220534 u)) : Tendsto (fun i => Real.log (u i) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.v115716 fun i => Real.log (u i))) ∧ 0 ≤ R.v115716 fun i => Real.log (u i) := by
  obtain ⟨C, w819175, hC⟩ := h.v391777
  have hb : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) ≤ C * R.J i := by
    filter_upwards [hC, w508728.eventually_ge_atTop 0] with i hi w513829
    rcases (u i).eq_zero_or_pos with h0 | h0
    · simpa [h0] using mul_nonneg w819175 w513829
    · rw [Real.log_le_iff_le_exp (by exact_mod_cast h0)]
      simpa using hi
  have := w421759 (Eventually.of_forall fun i => Real.log_natCast_nonneg (u i)) hb
  exact ⟨this.1, this.2.1⟩
theorem v860484.add {u v : v998482} (h : R.v860484 u) (h' : R.v860484 v) : R.v860484 (u + v) := by
  obtain ⟨C, w819175, hC⟩ := h.v391777
  obtain ⟨D, hD0, hD⟩ := h'.v391777
  refine ⟨C + D + 1, ?_⟩
  filter_upwards [hC, hD, w508728.eventually_ge_atTop 1] with i hu w573381 w513829
  have h₁ : Real.exp (C * R.J i) ≤ Real.exp ((C + D) * R.J i) := by gcongr; linarith
  have h₂ : Real.exp (D * R.J i) ≤ Real.exp ((C + D) * R.J i) := by gcongr; linarith
  have h₃ : 2 ≤ Real.exp (R.J i) := by linarith [Real.add_one_le_exp (R.J i)]
  have h₄ := abs_add_le (u i : ℝ) (v i)
  rw [Pi.add_apply, Int.cast_add, add_mul, one_mul, Real.exp_add]
  nlinarith [Real.exp_pos ((C + D) * R.J i)]
theorem v860484.mul {u v : v998482} (h : R.v860484 u) (h' : R.v860484 v) : R.v860484 (u * v) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨D, hD⟩ := h'
  refine ⟨C + D, ?_⟩
  filter_upwards [hC, hD] with i hu w573381
  rw [Pi.mul_apply, Int.cast_mul, abs_mul, add_mul, Real.exp_add]
  gcongr
theorem v860484.v480196 {u : v998482} (h : R.v860484 u) : R.v860484 (-u) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, hC.mono fun i hi => by simpa using hi⟩
theorem w058786 (c : ℤ) : R.v860484 fun _ => c := by
  refine ⟨1, ?_⟩
  filter_upwards [w508728.eventually_ge_atTop |(c : ℝ)|] with i hi
  rw [one_mul]
  linarith [Real.add_one_le_exp (R.J i)]

theorem w939843 : R.w045432 fun _ => 0 := isBigO_zero _ _
theorem w045432.add {δ δ' : ℕ → ℝ} (h : R.w045432 δ) (h' : R.w045432 δ') : R.w045432 fun i => δ i + δ' i := IsBigO.add h h'
theorem w045432.v305283 {δ : ℕ → ℝ} (h : R.w045432 δ) (c : ℝ) : R.w045432 fun i => c * δ i := IsBigO.const_mul_left h c
theorem w045432.v078602 {δ : σ → ℕ → ℝ} (h : ∀ α, R.w045432 (δ α)) : R.w045432 fun i => ∑ α, δ α i :=
  IsBigO.fun_sum fun α _ => h α
theorem w045432.mono' {δ δ' : ℕ → ℝ} (h : R.w045432 δ') (h0 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ δ i)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), δ i ≤ δ' i) : R.w045432 δ := by
  refine (IsBigO.of_norm_eventuallyLE ?_).trans h
  filter_upwards [h0, hle] with i a b
  exact (Real.norm_of_nonneg a).trans_le b
theorem w045432.mono {δ δ' : ℕ → ℝ} (h : R.w045432 δ') (h0 : ∀ i, 0 ≤ δ i) (hle : ∀ i, δ i ≤ δ' i) : R.w045432 δ :=
  h.mono' (Eventually.of_forall h0) (Eventually.of_forall hle)
theorem w045432.congr' {δ δ' : ℕ → ℝ} (h : R.w045432 δ) (e : ∀ᶠ i in (R.U : Filter ℕ), δ i = δ' i) : R.w045432 δ' :=
  IsBigO.congr' h e EventuallyEq.rfl

theorem w327375.v419109 (Z : w453644) : R.w327375 Z Z := by simpa [w327375] using w939843
theorem w327375.symm {Z Z'} (h : R.w327375 Z Z') : R.w327375 Z' Z := by simpa only [w327375, ne_comm] using h
theorem w327375.comp {Z Z' : σ → w453644} (h : ∀ α, R.w327375 (Z α) (Z' α)) (f : ℕ → (σ → ℤ) → ℤ) :
    R.w327375 (fun i ω => f i fun α => Z α i ω) fun i ω => f i fun α => Z' α i ω :=
  (w045432.v078602 h).mono (fun _ => measureReal_nonneg) fun i =>
    le_trans (measureReal_mono fun _ hω hc => hω (congrArg (f i) hc)) (w102993 (Z · i) (Z' · i))

theorem w294322.symm {Z Z' : σ → w453644} (h : R.w294322 Z Z') : R.w294322 Z' Z :=
  w045432.congr' h (Eventually.of_forall fun _ => w215416 _ _)
theorem w925444 {Z Z' : σ → w453644} (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i))
    (h : ∀ α, R.w327375 (Z α) (Z' α)) : R.w294322 Z Z' :=
  (w045432.v078602 h).mono (fun _ => w859181 _ _) fun i =>
    (w634201 (w080701.Loc.v361912 (l · i)) (w080701.Loc.v361912 (l' · i))).trans (w102993 (Z · i) (Z' · i))
theorem w000552 {Z : σ → w453644} (l : ∀ α i, Loc (Z α i)) (g : w675311) : R.w294322 (fun α => g • Z α) Z := by
  refine w939843.congr' (Eventually.of_forall fun i => ?_)
  have h := Measure.map_map (μ := w682678) (w628370 (l · i)) (w194019 (g i)⁻¹)
  rw [w376822] at h
  rw [h]
  exact (w883264 _).symm

theorem v490046.w558811 {Z Z' : σ → w453644} {z} (h : R.v490046 Z z) (l' : ∀ α i, Loc (Z' α i))
    (hl : R.w294322 Z Z') : R.v490046 Z' z :=
  ⟨l', h.2.1, (w045432.add hl.symm h.2.2).mono (fun _ => w859181 _ _) fun _ => w460993 _ _ _⟩
theorem v490046.w456177 {Z Z' : σ → w453644} {z} (h : R.v490046 Z z) (h' : R.v490046 Z' z) : R.w294322 Z Z' :=
  (w045432.add h.2.2 h'.2.2).mono (fun _ => w859181 _ _) fun _ =>
    (w460993 _ _ _).trans_eq (congrArg _ (w215416 _ _))
theorem v490046.smul {Z : σ → w453644} {z} (h : R.v490046 Z z) (g : w675311) : R.v490046 (fun α => g • Z α) z :=
  h.w558811 (fun α i => (h.1 α i).w205776 (g i)) (w000552 h.1 g).symm

theorem v490046.w542664 {Z : σ → w453644} {z} (h : R.v490046 Z z) {β : Type} [MeasurableSpace β]
    [DiscreteMeasurableSpace β] (F : ℕ → (σ → ℤ) → β) :
    R.w045432 fun i => w514042 (w682678.map fun ω => F i fun α => Z α i ω) ((Measure.pi fun α => w631431 (z α i)).map (F i)) := by
  refine w045432.mono h.2.2 (fun _ => w859181 _ _) fun i => ?_
  have := w095889 (w682678.map fun ω α => Z α i ω) (Measure.pi fun α => w631431 (z α i)) (F i)
  rwa [Measure.map_map Measurable.of_discrete (w628370 (h.1 · i))] at this

theorem v490046.comp {Z : σ → w453644} {z} (h : R.v490046 Z z) (e : τ ↪ σ) : R.v490046 (Z ∘ e) (z ∘ e) :=
  ⟨fun β => h.1 (e β), fun β => h.2.1 (e β), by
    simpa only [w594725.w141586, Function.comp_apply] using h.w542664 fun _ x β => x (e β)⟩
theorem v490046.w905906 {Z : σ → w453644} {z} (h : R.v490046 Z z) (α : σ) : R.v322820 (Z α) (z α) :=
  h.comp ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩

theorem v322820.w477081 {Z z} (h : R.v322820 Z z) : R.w045432 fun i => w514042 (w682678.map (Z i)) (w631431 (z i)) := by
  simpa only [w594725.w184178] using v490046.w542664 h fun _ x => x ()

theorem w866993 {Z : w453644} {z} (l : ∀ i, Loc (Z i)) (hz : R.w300071 z)
    (h : R.w045432 fun i => w514042 (w682678.map (Z i)) (w631431 (z i))) : R.v322820 Z z := by
  refine ⟨fun _ => l, fun _ => hz, h.mono (fun _ => w859181 _ _) fun i => ?_⟩
  have := w095889 (w682678.map (Z i)) (w631431 (z i)) fun x (_ : Unit) => x
  rwa [Measure.map_map Measurable.of_discrete (w208564 (l i)), w594725.w969044] at this

theorem v322820.v746011 {Z z} (h : R.v322820 Z z) : R.w098372 Z fun i => Real.exp (z i) := by
  refine h.w477081.mono (fun _ => measureReal_nonneg) fun i => ?_
  have := w432948 (w682678.map (Z i)) (w631431 (z i)) {x | Real.exp (z i) < |(x : ℝ)|}
  rw [map_measureReal_apply (w208564 (h.1 () i)) MeasurableSet.of_discrete, measureReal_def (w631431 _),
    w594725.w933018, ENNReal.toReal_zero, sub_zero] at this
  exact (le_abs_self _).trans this

theorem v490046.w393140 {Z : σ → w453644} {z} (h : R.v490046 Z z) (α : σ) (e : τ → σ) (he : ∀ β, e β ≠ α) :
    R.w172008 (Z α) (Z ∘ e) := by
  have h₀ := h.w542664 fun _ x => (x α, fun β => x (e β))
  have h₁ := h.w542664 fun _ x => x α
  have h₂ := h.w542664 fun _ x β => x (e β)
  refine (h₀.add (h₁.add h₂)).mono (fun _ => w859181 _ _) fun i => (w460993 _ _ _).trans (add_le_add le_rfl ?_)
  rw [w594725.w865550 _ α e he, w215416]
  exact w030967 _ _ _ _
theorem w172008.comp {Z : w453644} {V : σ → w453644} (l : ∀ i, Loc (Z i)) (l' : ∀ α i, Loc (V α i)) (h : R.w172008 Z V)
    (f : τ → ℕ → (σ → ℤ) → ℤ) : R.w172008 Z fun β i ω => f β i fun α => V α i ω := by
  refine w045432.mono h (fun _ => w859181 _ _) fun i => ?_
  have := w095889 (w682678.map fun ω => (Z i ω, fun α => V α i ω)) ((w682678.map (Z i)).prod (w682678.map fun ω α => V α i ω))
    (Prod.map id fun x β => f β i x)
  rwa [Measure.map_map Measurable.of_discrete ((w208564 (l i)).prodMk (w628370 (l' · i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (w628370 (l' · i))] at this
theorem w413729 {Z : w453644} {V : σ → w453644} (l : ∀ i, Loc (Z i)) (l' : ∀ α i, Loc (V α i))
    (h : ∀ i, ProbabilityTheory.IndepFun (Z i) (fun ω α => V α i ω) w682678) : R.w172008 Z V := by
  refine w939843.congr' (Eventually.of_forall fun i => ?_)
  rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map (w208564 (l i)).aemeasurable
    (w628370 (l' · i)).aemeasurable).1 (h i), w883264]
theorem v490046.option {V : σ → w453644} {v} (h : R.v490046 V v) {Z z} (w512847 : R.v322820 Z z) (hi : R.w172008 Z V) :
    R.v490046 (fun o : Option σ => o.elim Z V) fun o => o.elim z v := by
  refine ⟨?_, ?_, (w045432.add hi (w512847.w477081.add h.2.2)).mono (fun _ => w859181 _ _) fun i => ?_⟩
  · rintro (_ | α)
    exacts [w512847.1 (), h.1 α]
  · rintro (_ | α)
    exacts [w512847.2.1 (), h.2.1 α]
  have h₁ := w095889 (w682678.map fun ω => (Z i ω, fun α => V α i ω))
    ((w631431 (z i)).prod (Measure.pi fun α => w631431 (v α i))) fun c (o : Option σ) => o.elim c.1 c.2
  rw [Measure.map_map Measurable.of_discrete ((w208564 (w512847.1 () i)).prodMk (w628370 (h.1 · i))),
    w594725.w072918] at h₁
  refine le_trans (le_of_eq ?_) (h₁.trans ((w460993 _ _ _).trans (add_le_add le_rfl (w030967 _ _ _ _))))
  congr 2
  · funext ω o
    cases o <;> rfl
  · funext o
    cases o <;> rfl

theorem w334142 {Z Z' : σ → w453644} (h : ∀ α i, Loc (Z α i)) (h' : ∀ α i, Loc (Z' α i))
    (hl : R.w294322 Z Z') : ∃ g : w675311, ∀ α, R.w327375 (g • Z α) (Z' α) := by
  choose g hg using fun i => w274642 (w080701.Loc.v361912 (h · i)) (w080701.Loc.v361912 (h' · i))
  refine ⟨g, fun α => w045432.mono hl (fun _ => measureReal_nonneg) fun i => le_trans ?_ (hg i)⟩
  exact measureReal_mono fun ω hω hc => hω (congrFun hc α)

private theorem w859302 {Z : σ → w453644} (h : ∀ α i, Loc (Z α i)) {w : τ → ℕ → ℝ} (hw : ∀ β, R.w300071 (w β)) :
    ∃ W : τ → w453644, R.v490046 W w ∧ (∀ i, w682678.map (fun ω β => W β i ω) = Measure.pi fun β => w631431 (w β i)) ∧
      ∀ i, ProbabilityTheory.IndepFun (fun ω β => W β i ω) (fun ω α => Z α i ω) w682678 := by
  choose W hl w451795 hi using fun i => w057984 (w080701.Loc.v361912 (h · i)) (w · i)
  refine ⟨fun β i => W i β, ⟨fun β i => hl i β, hw, ?_⟩, w451795, hi⟩
  simpa only [w451795, w883264] using w939843

theorem w215328 {Z : σ → w453644} (h : ∀ α i, Loc (Z α i)) {w : ℕ → ℝ} (hw : R.w300071 w) :
    ∃ W : w453644, R.v322820 W w ∧ ∀ i, ProbabilityTheory.IndepFun (W i) (fun ω α => Z α i ω) w682678 := by
  obtain ⟨W, hW, -, hi⟩ := w859302 h (w := fun _ : Unit => w) fun _ => hw
  exact ⟨W (), hW.w905906 (), fun i => (hi i).comp (measurable_pi_apply ()) measurable_id⟩
theorem w069119 {Z : σ → w453644} (h : ∀ α i, Loc (Z α i)) {w : τ → ℕ → ℝ} (hw : ∀ β, R.w300071 (w β)) :
    ∃ W : τ → w453644, R.v490046 W w ∧
      (∀ i, ProbabilityTheory.IndepFun (fun ω β => W β i ω) (fun ω α => Z α i ω) w682678) ∧
      ∀ {ρ : Type} [Fintype ρ] (f : ρ → ℕ → (σ → ℤ) → ℤ) (y : ρ → ℕ → ℝ),
        R.v490046 (fun γ i ω => f γ i fun α => Z α i ω) y →
        R.v490046 (Sum.elim (fun γ i ω => f γ i fun α => Z α i ω) W) (Sum.elim y w) := by
  obtain ⟨W, hW, w451795, hi⟩ := w859302 h hw
  refine ⟨W, hW, hi, fun {ρ} _ f y hY => ⟨?_, ?_, hY.2.2.mono (fun _ => w859181 _ _) fun i => ?_⟩⟩
  · rintro (γ | β)
    exacts [hY.1 γ, hW.1 β]
  · rintro (γ | β)
    exacts [hY.2.1 γ, hw β]
  have w117776 := w628370 (hY.1 · i)
  have w487940 := w628370 (hW.1 · i)
  have hind : ProbabilityTheory.IndepFun (fun ω γ => f γ i fun α => Z α i ω) (fun ω β => W β i ω) w682678 :=
    (hi i).symm.comp (φ := fun x γ => f γ i x) Measurable.of_discrete measurable_id
  have h₁ := w095889 (w682678.map fun ω => (fun γ => f γ i fun α => Z α i ω, fun β => W β i ω))
    ((Measure.pi fun γ => w631431 (y γ i)).prod (Measure.pi fun β => w631431 (w β i))) fun c => Sum.elim c.1 c.2
  rw [Measure.map_map Measurable.of_discrete (w117776.prodMk w487940), w594725.w592048,
    (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map w117776.aemeasurable w487940.aemeasurable).1 hind, w451795] at h₁
  refine le_trans (le_of_eq ?_) (h₁.trans ((w030967 _ _ _ _).trans_eq (by rw [w883264, add_zero])))
  congr 2
  · funext ω s
    cases s <;> rfl
  · funext s
    cases s <;> rfl

private def w358444 (I : Finset v642603) : Subgroup w354531 where
  carrier := {k | ∀ ω, ∀ m ∈ I, k.1 ω m = ω m}
  one_mem' _ _ _ := rfl
  mul_mem' {_ k'} hk hk' ω m hm := (hk (k'.1 ω) m hm).trans (hk' ω m hm)
  inv_mem' {k} hk ω m hm := (hk (k.1.symm ω) m hm).symm.trans (congrFun (k.1.apply_symm_apply ω) m)

theorem w686907.v019644 {ι : Type} {H : ι → Set w675311} (h : w686907 H) (a : ι) :
    ∃ K : Subgroup w675311, (K : Set w675311) = H a := by
  obtain ⟨g, I, -, hH⟩ := h
  refine ⟨(Subgroup.pi Set.univ fun i => w358444 (I a i)).comap (MulAut.conj g⁻¹).toMonoidHom, ?_⟩
  rw [hH]
  ext k
  simp only [SetLike.mem_coe, Subgroup.mem_comap, Subgroup.mem_pi, Set.mem_univ, forall_const, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, inv_inv]
  rfl
end w913560

end w357961.w075803
