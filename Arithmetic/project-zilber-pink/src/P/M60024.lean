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
  simpa only [Function.comp_def, w357961.w080701.w063112.w977548 hI] using
    (measurable_of_countable fun x => f (v973109 I x)).comp
        (w357961.w080701.w063112.w357407 I)
private theorem w110413 (n : v642603) : Loc fun ω : w131897 => ω n :=
  ⟨{n}, fun _ _ h => h n (by simp)⟩
theorem w194019 (g : w354531) : Measurable (g.1 : w131897 → w131897) :=
  measurable_pi_iff.2 fun m => w208564 ((w110413 m).w205776 g⁻¹)
theorem w376822 (g : w354531) : w682678.map g.1 = w682678 := by
  refine ext_of_generate_finite _ generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders (fun C hC => ?_) (by simp [Measure.map_apply (w194019 g)])
  obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders C).1 hC
  have := w357961.w080701.w428642 g⁻¹ (A := fun ω : w131897 => ω ∈ cylinder s S)
    ⟨s, fun x y h => by simp only [mem_cylinder]; congr 1; exact funext fun i => h i i.2⟩
  rw [Measure.map_apply (w194019 g) (hS.cylinder s)]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 this
instance (z : ℝ) : IsProbabilityMeasure (w631431 z) := w594725.w113024 z

section w591753
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β]
theorem w859181 (p q : Measure α) : 0 ≤ w514042 p q :=
  Real.iSup_nonneg fun _ => abs_nonneg _
theorem w215416 (p q : Measure α) : w514042 p q = w514042 q p :=
  congrArg iSup (funext fun _ => abs_sub_comm _ _)
@[simp] theorem w883264 (p : Measure α) : w514042 p p = 0 := by
  simp [w514042]
variable (p q r : Measure α) [IsProbabilityMeasure p] [IsProbabilityMeasure q] [IsProbabilityMeasure
    r]
theorem w432948 (A : Set α) : |p.real A - q.real A| ≤ w514042 p q :=
  le_ciSup (f := fun B => |p.real B - q.real B|) ⟨1, by
    rintro _ ⟨B, rfl⟩
    exact abs_sub_le_iff.2 ⟨(sub_le_self _ measureReal_nonneg).trans measureReal_le_one,
      (sub_le_self _ measureReal_nonneg).trans measureReal_le_one⟩⟩ A
theorem w460993 : w514042 p r ≤ w514042 p q + w514042 q r :=
  ciSup_le fun A => (abs_sub_le _ _ _).trans (add_le_add (w432948 p q A)
      (w432948 q r A))
theorem w095889 (f : α → β) : w514042 (p.map f) (q.map f) ≤ w514042 p q :=
  ciSup_le fun B => by
    rw [map_measureReal_apply .of_discrete .of_discrete,
        map_measureReal_apply .of_discrete .of_discrete]
    exact w432948 p q _
private theorem w079283 (A : Set α) : p A ≤ q A + ENNReal.ofReal (w514042 p q) := by
  rw [← ofReal_measureReal, ← ofReal_measureReal (μ := q), ← ENNReal.ofReal_add measureReal_nonneg
      (w859181 p q)]
  exact ENNReal.ofReal_le_ofReal (by linarith [(le_abs_self _).trans (w432948 p q A)])
private theorem w706660 (p' q' : Measure β) [IsProbabilityMeasure p'] [IsProbabilityMeasure q']
    {A : Set (α × β)} (hA : MeasurableSet A) : (p.prod p').real A ≤ (q.prod q').real A +
        (w514042 p q + w514042 p' q') := by
  have n := w859181 p q
  have n' := w859181 p' q'
  have s1 : p.prod p' A ≤ q.prod p' A + ENNReal.ofReal (w514042 p q) := by
    rw [Measure.prod_apply_symm hA, Measure.prod_apply_symm hA]
    refine (lintegral_mono fun y => w079283 p q _).trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  have s2 : q.prod p' A ≤ q.prod q' A + ENNReal.ofReal (w514042 p' q') := by
    rw [Measure.prod_apply hA, Measure.prod_apply hA]
    refine (lintegral_mono fun x => w079283 p' q' _).trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ofReal_measureReal,
    add_comm (ENNReal.ofReal (w514042 p q)), ← add_assoc]
  exact s1.trans (by gcongr)
theorem w030967 [Countable β] (p' q' : Measure β) [IsProbabilityMeasure p'] [IsProbabilityMeasure
    q'] :
    w514042 (p.prod p') (q.prod q') ≤ w514042 p q + w514042 p' q' := by
  refine ciSup_le fun A => ?_
  have hA : MeasurableSet A := by
    rw [show A = ⋃ b : β, {a | (a, b) ∈ A} ×ˢ {b} by ext ⟨a, b⟩; simp]
    exact .iUnion fun b => MeasurableSet.of_discrete.prod .of_discrete
  have h1 := w706660 p q p' q' hA
  have h2 := w706660 q p q' p' hA
  rw [w215416 q, w215416 q'] at h2
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
theorem w721772 [Countable α] {σ : Type} [Fintype σ] (μ ν : σ → Measure α) [∀ a,
    IsProbabilityMeasure (μ a)]
    [∀ a, IsProbabilityMeasure (ν a)] : w514042 (Measure.pi μ) (Measure.pi ν) ≤ ∑ a, w514042 (μ a) (ν a) := by
  classical
  revert μ ν
  refine Fintype.induction_empty_option (P := fun σ _ => ∀ (μ ν : σ → Measure α)
    [∀ a, IsProbabilityMeasure (μ a)] [∀ a, IsProbabilityMeasure (ν a)],
    w514042 (Measure.pi μ) (Measure.pi ν) ≤ ∑ a, w514042 (μ a) (ν a)) ?_ ?_ ?_ σ
  · intro σ' τ' _ e ih μ ν _ _
    letI := Fintype.ofEquiv τ' e.symm
    rw [← (measurePreserving_piCongrLeft (μ := μ) e).map_eq,
      ← (measurePreserving_piCongrLeft (μ := ν) e).map_eq,
      ← e.sum_comp fun a => w514042 (μ a) (ν a)]
    exact (w095889 _ _ _).trans (ih (fun a => μ (e a)) fun a => ν (e a))
  · intro μ ν _ _
    simp [Measure.pi_of_empty μ, Measure.pi_of_empty ν]
  · intro σ' _ ih μ ν _ _
    have e : ∀ κ : Option σ' → Measure α, κ = fun o => o.elim (κ none) fun a => κ (some a) :=
      fun κ => funext fun o => by cases o <;> rfl
    conv_lhs => rw [e μ, e ν, ← w594725.w072918, ← w594725.w072918]
    rw [Fintype.sum_option]
    exact (w095889 _ _ _).trans ((w030967 _ _ _ _).trans (add_le_add_right (ih _ _) _))
theorem w634201 {f g : w131897 → α} (hf : Loc f) (hg : Loc g) :
    w514042 (w682678.map f) (w682678.map g) ≤ w682678.real {ω | f ω ≠ g ω} := by
  refine ciSup_le fun A => abs_sub_le_iff.2 ⟨?_, ?_⟩ <;>
    rw [map_measureReal_apply (w208564 hf) .of_discrete,
      map_measureReal_apply (w208564 hg) .of_discrete, sub_le_iff_le_add'] <;>
    exact (measureReal_mono fun ω h => by by_cases e : f ω = g ω <;> simp_all).trans
      (measureReal_union_le _ _)
end w591753

theorem w628370 {σ : Type} {Z : σ → w131897 → ℤ} (h : ∀ α, Loc
    (Z α)) : Measurable fun ω α => Z α ω :=
  measurable_pi_iff.2 fun α => w208564 (h α)
theorem w102993 {σ : Type} [Fintype σ] (Z Z' : σ → w131897 → ℤ) :
    w682678.real {ω | (fun α => Z α ω) ≠ fun α => Z' α ω} ≤ ∑ α, w682678.real {ω | Z α ω ≠ Z' α ω} :=
  (measureReal_mono fun ω hω => by simpa [funext_iff] using hω).trans
      (measureReal_iUnion_fintype_le _)
theorem w561115 {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β] [Countable α] [Countable β] {f : w131897 → α} {g : w131897 → β}
        (h : Indep f g) :
    ProbabilityTheory.IndepFun f g w682678 := by
  rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _ _
  have := w357961.w080701.w063112.w880111 h (· ∈ s) (· ∈ t)
  rwa [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)), ENNReal.toReal_mul]
open Classical in
private theorem w930292 {τ : Type} [Fintype τ] {w : τ → ℝ} {E : w131897 → ∀ β, w594725.box
    (w β)} (hE : w369767 E) :
    w682678.map (fun ω β => (E ω β : ℤ)) = Measure.pi fun β => w631431 (w β) := by
  have hm : Measurable fun ω β => (E ω β : ℤ) :=
    measurable_pi_iff.2 fun β => w208564 (hE.1.comp fun e => (e β : ℤ))
  refine Measure.ext_iff_singleton.2 fun x => ?_
  rw [Measure.map_apply hm (measurableSet_singleton x), ← Set.univ_pi_singleton, Measure.pi_pi]
  by_cases hx : ∀ β, x β ∈ w594725.box (w β)
  · have e := hE.2 fun β => ⟨x β, hx β⟩
    have : (fun ω β => (E ω β : ℤ)) ⁻¹' Set.univ.pi (fun β => {x β}) = {ω | E ω = fun β => ⟨x β,
        hx β⟩} := by
      ext ω; simp [funext_iff, Subtype.ext_iff]
    rw [this, ← ofReal_measureReal]
    simp only [w357961.w080701.v780494] at e
    rw [e]
    simp [w594725.w851286, hx, Fintype.card_pi]
    rw [← Finset.prod_inv_distrib, ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨0,
        w594725.w839673 _⟩)),
      ENNReal.ofReal_natCast]
  · push_neg at hx
    obtain ⟨β, hβ⟩ := hx
    rw [Finset.prod_eq_zero (Finset.mem_univ β) (by rw [w594725.w851286, if_neg hβ])]
    exact measure_mono_null (fun ω h => hβ (Set.mem_singleton_iff.1 (h β trivial) ▸
        (E ω β).2)) measure_empty
private theorem w057984 {σ τ : Type} [Fintype σ] [Fintype τ] {Z : w131897 → σ → ℤ} (h : Loc Z)
    (w : τ → ℝ) :
    ∃ W : τ → w131897 → ℤ, (∀ β, Loc (W β)) ∧ (w682678.map (fun ω β => W β ω) = Measure.pi fun β => w631431
        (w β)) ∧
      ProbabilityTheory.IndepFun (fun ω β => W β ω) Z w682678 := by
  classical
  haveI : Nonempty (∀ β, w594725.box (w β)) := ⟨fun β => ⟨0, w594725.w839673 _⟩⟩
  obtain ⟨E, hE, hi⟩ := w357961.w080701.w264918 (∀ β, w594725.box (w β)) h
  exact ⟨fun β ω => E ω β, fun β => hE.1.comp fun e => (e β : ℤ), w930292 hE,
    w561115 (hi.mono (w357961.w080701.w063112.w733382 E fun e β => (e β : ℤ))
      (w357961.w080701.w063112.w656511 Z))⟩
theorem w274642 {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] {f f' : w131897 → α}
    (h : Loc f)
    (h' : Loc f') : ∃ g : w354531, w682678.real {ω | w205776 g f ω ≠ f' ω} ≤ w514042 (w682678.map f) (w682678.map f') := by
  obtain ⟨I, hI, hI'⟩ := w357961.w080701.w063112.w334028 h h'
  obtain ⟨g, -, hg⟩ := w357961.w080701.w872715 hI hI' fun A => by
    have := w432948 (w682678.map f) (w682678.map f') A
    rw [map_measureReal_apply (w208564 h) .of_discrete,
      map_measureReal_apply (w208564 h') .of_discrete] at this
    exact (le_abs_self _).trans this
  exact ⟨g, hg⟩
namespace w913560
variable {R : w913560} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem w508728 : Tendsto R.J (R.U : Filter ℕ) atTop :=
  R.w513829.mono_left R.hU
theorem v064218 {f : ℕ → ℝ} {C : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), |f i| ≤ C) :
    Tendsto f (R.U : Filter ℕ) (𝓝 (R.v054060 f)) := by
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds (R.U.map f)
    (Filter.le_principal_iff.2 (h.mono fun i hi => abs_le.1 hi))
  exact tendsto_nhds_limUnder ⟨x, hx⟩
theorem v999886 {f : ℕ → ℝ} {x : ℝ} (h : Tendsto f (R.U : Filter ℕ) (𝓝 x)) : R.v054060 f = x :=
  h.limUnder_eq
private theorem w421759 {z : ℕ → ℝ} {c : ℝ} (h0 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z i ≤ c * R.J i) :
    Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.v115716 z)) ∧ 0 ≤ R.v115716 z ∧ R.v115716 z ≤ c := by
  have hb : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i / R.J i ∧ z i / R.J i ≤ c := by
    filter_upwards [h0, h1, R.w508728.eventually_gt_atTop 0] with i a b w513829
    exact ⟨div_nonneg a w513829.le, (div_le_iff₀ w513829).2 b⟩
  have hT := R.v064218 (C := c) (hb.mono fun i hi => abs_le.2 ⟨by linarith [hi.1, hi.2], hi.2⟩)
  exact ⟨hT, ge_of_tendsto hT (hb.mono fun i => And.left), le_of_tendsto hT
      (hb.mono fun i => And.right)⟩
theorem w300071.v479103 {z} (h : R.w300071 z) : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i :=
  h.1.mono fun i hi => (sq_nonneg _).trans hi
theorem w300071.v840176 {z} (h : R.w300071 z) : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝
    (R.v115716 z)) :=
  (R.w421759 h.v479103 h.2.choose_spec.2).1
theorem w300071.w748896 {z} (h : R.w300071 z) : 0 ≤ R.v115716 z ∧ R.v115716 z < 2 :=
  have := R.w421759 h.v479103 h.2.choose_spec.2
  ⟨this.2.1, this.2.2.trans_lt h.2.choose_spec.1⟩
theorem w341503 {z : ℕ → ℝ} {t : ℝ} (h0 : ∀ᶠ i in (R.U : Filter ℕ), R.w195082 i ≤ z i)
    (ht : t < 2)
    (h : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) : R.w300071 z ∧ R.v115716 z = t := by
  refine ⟨⟨h0, (t + 2) / 2, by linarith, ?_⟩, R.v999886 h⟩
  filter_upwards [h.eventually (gt_mem_nhds (show t < (t + 2) / 2 by linarith)),
    R.w508728.eventually_gt_atTop 0] with i a w513829
  exact ((div_lt_iff₀ w513829).1 a).le
private theorem v860484.v391777 {u : v998482} (h : R.v860484 u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in (R.U : Filter ℕ), (|u i| : ℝ) ≤ Real.exp (C * R.J i) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  filter_upwards [hC, R.w508728.eventually_ge_atTop 0] with i a w513829
  exact a.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) w513829))
theorem v860484.w457222 {u : ℕ → ℕ} (h : R.v860484 (w220534 u)) : Tendsto (fun i => Real.log (u i) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.v115716 fun i => Real.log (u i))) ∧ 0 ≤ R.v115716 fun i => Real.log (u i) := by
  obtain ⟨C, hC, hb⟩ := v860484.v391777 h
  have := R.w421759 (z := fun i => Real.log (u i)) (c := C)
    (.of_forall fun i => Real.log_natCast_nonneg _) ?_
  · exact ⟨this.1, this.2.1⟩
  filter_upwards [hb, R.w508728.eventually_ge_atTop 0] with i hi w513829
  rcases Nat.eq_zero_or_pos (u i) with h0 | h0
  · simp [h0, mul_nonneg hC w513829]
  · rw [Real.log_le_iff_le_exp (by exact_mod_cast h0)]
    simpa [w220534] using hi
theorem v860484.add {u v : v998482} (h : R.v860484 u) (h' : R.v860484 v) : R.v860484 (u + v) := by
  obtain ⟨C, hC, hu⟩ := v860484.v391777 h
  obtain ⟨C', hC', w573381⟩ := v860484.v391777 h'
  refine ⟨C + C' + 1, ?_⟩
  filter_upwards [hu, w573381, R.w508728.eventually_ge_atTop 1] with i a b w513829
  rw [add_mul _ 1, one_mul, Real.exp_add]
  simp only [Pi.add_apply, Int.cast_add]
  linarith [abs_add_le (u i : ℝ) (v i), Real.exp_le_exp.2 (show C * R.J i ≤
      (C + C') * R.J i by nlinarith),
    Real.exp_le_exp.2 (show C' * R.J i ≤ (C + C') * R.J i by nlinarith),
    mul_le_mul_of_nonneg_left (show 2 ≤ Real.exp (R.J i) by linarith [Real.add_one_le_exp (R.J i)])
      (Real.exp_pos ((C + C') * R.J i)).le]
theorem v860484.mul {u v : v998482} (h : R.v860484 u) (h' : R.v860484 v) : R.v860484 (u * v) := by
  obtain ⟨C, hu⟩ := h
  obtain ⟨C', w573381⟩ := h'
  refine ⟨C + C', ?_⟩
  filter_upwards [hu, w573381] with i a b
  simp only [Pi.mul_apply, Int.cast_mul, abs_mul, add_mul, Real.exp_add]
  exact mul_le_mul a b (abs_nonneg _) (Real.exp_pos _).le
theorem v860484.v480196 {u : v998482} (h : R.v860484 u) : R.v860484 (-u) := by
  simpa [w913560.v860484] using h
theorem w058786 (c : ℤ) : R.v860484 fun _ => c := by
  refine ⟨|(c : ℝ)|, ?_⟩
  filter_upwards [R.w508728.eventually_ge_atTop 1] with i w513829
  nlinarith [Real.add_one_le_exp (|(c : ℝ)| * R.J i), abs_nonneg (c : ℝ)]

theorem w939843 : R.w045432 fun _ => 0 :=
  isBigO_zero _ _
theorem w045432.add {δ δ' : ℕ → ℝ} (h : R.w045432 δ) (h' : R.w045432 δ') : R.w045432 fun i => δ i + δ' i :=
  IsBigO.add h h'
theorem w045432.v305283 {δ : ℕ → ℝ} (h : R.w045432 δ) (c : ℝ) : R.w045432 fun i => c * δ i :=
  h.const_mul_left c
theorem w045432.v078602 {δ : σ → ℕ → ℝ} (h : ∀ α, R.w045432 (δ α)) : R.w045432 fun i => ∑ α, δ α i :=
  (IsBigO.sum fun α _ => h α).congr_left fun i => Finset.sum_apply i _ _
theorem w045432.mono' {δ δ' : ℕ → ℝ} (h : R.w045432 δ') (h0 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ δ i)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), δ i ≤ δ' i) : R.w045432 δ :=
  (IsBigO.of_bound 1 (by
    filter_upwards [h0, hle] with i a b
    rw [Real.norm_of_nonneg a, Real.norm_of_nonneg (a.trans b)]
    linarith)).trans h
theorem w045432.mono {δ δ' : ℕ → ℝ} (h : R.w045432 δ') (h0 : ∀ i, 0 ≤ δ i) (hle : ∀ i,
    δ i ≤ δ' i) : R.w045432 δ :=
  h.mono' (.of_forall h0) (.of_forall hle)
theorem w045432.congr' {δ δ' : ℕ → ℝ} (h : R.w045432 δ) (e : ∀ᶠ i in (R.U : Filter ℕ),
    δ i = δ' i) : R.w045432 δ' :=
  IsBigO.congr' h e .rfl

theorem w327375.v419109 (Z : w453644) : R.w327375 Z Z := by
  unfold w913560.w327375
  simpa using R.w939843
theorem w327375.symm {Z Z'} (h : R.w327375 Z Z') : R.w327375 Z' Z :=
  w045432.congr' h (.of_forall fun i => congrArg w682678.real (Set.ext fun _ => ne_comm))
theorem w327375.comp {Z Z' : σ → w453644} (h : ∀ α, R.w327375 (Z α) (Z' α)) (f : ℕ → (σ → ℤ) → ℤ) :
    R.w327375 (fun i ω => f i fun α => Z α i ω) fun i ω => f i fun α => Z' α i ω :=
  (w045432.v078602 (δ := fun α i => w682678.real {ω | Z α i ω ≠ Z' α i ω}) h).mono (fun i => measureReal_nonneg)
    fun i =>
    (w102993 (fun α => Z α i) fun α => Z' α i).trans' (measureReal_mono fun ω hω e => hω
        (congrArg (f i) e))

theorem w294322.symm {Z Z' : σ → w453644} (h : R.w294322 Z Z') : R.w294322 Z' Z :=
  w045432.congr' h (.of_forall fun i => w215416 _ _)
theorem w925444 {Z Z' : σ → w453644} (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i))
    (h : ∀ α, R.w327375 (Z α) (Z' α)) : R.w294322 Z Z' :=
  (w045432.v078602 h).mono (fun i => w859181 _ _) fun i =>
    (w634201 (w357961.w080701.Loc.v361912 (l · i)) (w357961.w080701.Loc.v361912 (l' · i))).trans
        (w102993 _ _)
theorem w000552 {Z : σ → w453644} (l : ∀ α i, Loc (Z α i)) (g : w675311) : R.w294322
    (fun α => g • Z α) Z := by
  refine w939843.congr' (.of_forall fun i => ?_)
  have e : (w682678.map fun ω α => (g • Z α) i ω) = w682678.map fun ω α => Z α i ω := by
    conv_rhs => rw [← w376822 (g i)⁻¹]
    rw [Measure.map_map (w628370 (l · i)) (w194019 _)]
    rfl
  simp only [e, w883264]

theorem v490046.w558811 {Z Z' : σ → w453644} {z} (h : R.v490046 Z z) (l' : ∀ α i, Loc (Z' α i))
    (hl : R.w294322 Z Z') : R.v490046 Z' z :=
  ⟨l', h.2.1, (w045432.add hl.symm h.2.2).mono (fun i => w859181 _ _) fun i => w460993 _ _ _⟩
theorem v490046.w456177 {Z Z' : σ → w453644} {z} (h : R.v490046 Z z)
    (h' : R.v490046 Z' z) : R.w294322 Z Z' :=
  (w045432.add h.2.2 h'.2.2).mono (fun i => w859181 _ _) fun i =>
    (w460993 _ (Measure.pi fun α => w631431 (z α i)) _).trans (by rw [w215416 (Measure.pi _)])
theorem v490046.smul {Z : σ → w453644} {z} (h : R.v490046 Z z) (g : w675311) : R.v490046
    (fun α => g • Z α) z :=
  h.w558811 (fun α i => (h.1 α i).w205776 (g i)) (w000552 h.1 g).symm
theorem v490046.w542664 {Z : σ → w453644} {z} (h : R.v490046 Z z) {β : Type} [MeasurableSpace β]
    [DiscreteMeasurableSpace β] (F : ℕ → (σ → ℤ) → β) :
    R.w045432 fun i => w514042 (w682678.map fun ω => F i fun α => Z α i ω) ((Measure.pi fun α => w631431
        (z α i)).map (F i)) :=
  h.2.2.mono (fun i => w859181 _ _) fun i => by
    have e : w682678.map (fun ω => F i fun α => Z α i ω) = (w682678.map fun ω α => Z α i ω).map (F i) :=
      (Measure.map_map .of_discrete (w628370 (h.1 · i))).symm
    rw [e]
    exact w095889 _ _ _
theorem v490046.comp {Z : σ → w453644} {z} (h : R.v490046 Z z) (e : τ ↪ σ) : R.v490046 (Z ∘ e) (z ∘ e) :=
  ⟨fun β => h.1 (e β), fun β => h.2.1 (e β), h.2.2.mono (fun i => w859181 _ _) fun i => by
    have := w095889 (w682678.map fun ω α => Z α i ω) (Measure.pi fun α => w631431 (z α i)) fun x b => x
        (e b)
    rwa [w594725.w141586, Measure.map_map .of_discrete (w628370
        (h.1 · i))] at this⟩
theorem v490046.w905906 {Z : σ → w453644} {z} (h : R.v490046 Z z) (α : σ) : R.v322820 (Z α) (z α) :=
  h.comp ⟨fun _ => α, fun _ _ _ => rfl⟩
theorem v322820.w477081 {Z z} (h : R.v322820 Z z) : R.w045432 fun i => w514042 (w682678.map (Z i)) (w631431
    (z i)) :=
  h.2.2.mono (fun i => w859181 _ _) fun i => by
    have := w095889 (w682678.map fun ω (_ : Unit) => Z i ω) (Measure.pi fun _ : Unit => w631431
        (z i)) fun x => x ()
    rwa [w594725.w184178, Measure.map_map .of_discrete (w628370
        (Z := fun _ : Unit => Z i) fun _ => h.1 () i)] at this
theorem w866993 {Z : w453644} {z} (l : ∀ i, Loc (Z i)) (hz : R.w300071 z)
    (h : R.w045432 fun i => w514042 (w682678.map (Z i)) (w631431 (z i))) : R.v322820 Z z :=
  ⟨fun _ => l, fun _ => hz, h.mono (fun i => w859181 _ _) fun i => by
    have := w095889 (w682678.map (Z i)) (w631431 (z i)) fun x (_ : Unit) => x
    rwa [Measure.map_map .of_discrete (w208564 (l i)), w594725.w969044] at this⟩
theorem v322820.v746011 {Z z} (h : R.v322820 Z z) : R.w098372 Z fun i => Real.exp (z i) :=
  h.w477081.mono (fun i => measureReal_nonneg) fun i => by
    have := (le_abs_self _).trans (w432948 (w682678.map (Z i)) (w631431 (z i)) {x | Real.exp
        (z i) < |(x : ℝ)|})
    rwa [map_measureReal_apply (w208564 (h.1 () i)) .of_discrete, measureReal_def (w631431 _),
      w594725.w933018, ENNReal.toReal_zero, sub_zero] at this

theorem v490046.w393140 {Z : σ → w453644} {z} (h : R.v490046 Z z) (α : σ) (e : τ → σ) (he : ∀ β, e β ≠ α) :
    R.w172008 (Z α) (Z ∘ e) :=
  (((h.w542664 fun _ x => (x α, fun b => x (e b))).add (h.w542664 fun _ x => x α)).add
    (h.w542664 fun _ x b => x (e b))).mono (fun i => w859181 _ _) fun i => by
    simp only [w594725.w865550 _ α e he]
    exact (w460993 _ (((Measure.pi fun α => w631431 (z α i)).map fun x => x α).prod
      ((Measure.pi fun α => w631431 (z α i)).map fun x b => x (e b))) _).trans ((add_le_add_right
      ((w030967 _ _ _ _).trans_eq (congrArg₂ (· + ·) (w215416 _ _) (w215416 _ _))) _).trans_eq
      (add_assoc _ _ _).symm)
theorem w172008.comp {Z : w453644} {V : σ → w453644} (l : ∀ i, Loc (Z i)) (l' : ∀ α i, Loc (V α i))
    (h : R.w172008 Z V)
    (f : τ → ℕ → (σ → ℤ) → ℤ) : R.w172008 Z fun β i ω => f β i fun α => V α i ω :=
  h.mono (fun i => w859181 _ _) fun i => by
    have w575652 := w628370 (l' · i)
    have := w095889 (w682678.map fun ω => (Z i ω, fun α => V α i ω))
      ((w682678.map (Z i)).prod (w682678.map fun ω α => V α i ω)) (Prod.map id fun v β => f β i v)
    rwa [Measure.map_map .of_discrete ((w208564 (l i)).prodMk w575652),
      ← Measure.map_prod_map _ _ measurable_id .of_discrete, Measure.map_id,
      Measure.map_map .of_discrete w575652] at this
theorem w413729 {Z : w453644} {V : σ → w453644} (l : ∀ i, Loc (Z i)) (l' : ∀ α i, Loc (V α i))
    (h : ∀ i, ProbabilityTheory.IndepFun (Z i) (fun ω α => V α i ω) w682678) : R.w172008 Z V :=
  w939843.congr' (.of_forall fun i => by
    rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map (w208564 (l i)).aemeasurable
      (w628370 (l' · i)).aemeasurable).1 (h i), w883264])
theorem v490046.option {V : σ → w453644} {v} (h : R.v490046 V v) {Z z} (w512847 : R.v322820 Z z)
    (hi : R.w172008 Z V) :
    R.v490046 (fun o : Option σ => o.elim Z V) fun o => o.elim z v :=
  ⟨fun o => o.rec (w512847.1 ()) h.1, fun o => o.rec (w512847.2.1 ()) h.2.1,
    ((w045432.add hi w512847.w477081).add h.2.2).mono (fun i => w859181 _ _) fun i => by
    have mp := (w208564 (w512847.1 () i)).prodMk (w628370 (h.1 · i))
    have := w095889 (w682678.map fun ω => (Z i ω, fun α => V α i ω))
      ((w631431 (z i)).prod (Measure.pi fun α => w631431 (v α i))) fun c
          (o : Option σ) => o.elim c.1 c.2
    rw [w594725.w072918, Measure.map_map .of_discrete mp] at this
    refine le_trans (le_of_eq ?_) (this.trans ((w460993 _ ((w682678.map (Z i)).prod
      (w682678.map fun ω α => V α i ω)) _).trans ?_))
    · congr 2
      · funext ω o; cases o <;> rfl
      · funext o; cases o <;> rfl
    · exact (add_le_add_right (w030967 _ _ _ _) _).trans_eq (add_assoc _ _ _).symm⟩

theorem w334142 {Z Z' : σ → w453644} (h : ∀ α i, Loc (Z α i)) (h' : ∀ α i, Loc (Z' α i))
    (hl : R.w294322 Z Z') : ∃ g : w675311, ∀ α, R.w327375 (g • Z α) (Z' α) := by
  choose g hg using fun i => w274642 (w357961.w080701.Loc.v361912 (h · i)) (w357961.w080701.Loc.v361912
      (h' · i))
  exact ⟨g, fun α => w045432.mono hl (fun i => measureReal_nonneg) fun i =>
    (hg i).trans' (measureReal_mono fun ω hω e => hω (congrFun e α))⟩
private theorem w859302 {Z : σ → w453644} (h : ∀ α i, Loc (Z α i)) {w : τ → ℕ → ℝ} (hw : ∀ β,
    R.w300071 (w β)) :
    ∃ W : τ → w453644, R.v490046 W w ∧ (∀ i, w682678.map (fun ω β => W β i ω) = Measure.pi fun β => w631431
        (w β i)) ∧
      ∀ i, ProbabilityTheory.IndepFun (fun ω β => W β i ω) (fun ω α => Z α i ω) w682678 := by
  choose W hl hm hi using fun i => w057984 (w357961.w080701.Loc.v361912 (h · i)) fun β => w β i
  exact ⟨fun β i => W i β, ⟨fun β i => hl i β, hw, w939843.congr' (.of_forall fun i => by
    simp only [hm i, w883264])⟩, hm, hi⟩
theorem w215328 {Z : σ → w453644} (h : ∀ α i, Loc (Z α i)) {w : ℕ → ℝ} (hw : R.w300071 w) :
    ∃ W : w453644, R.v322820 W w ∧ ∀ i, ProbabilityTheory.IndepFun (W i) (fun ω α => Z α i ω) w682678 := by
  obtain ⟨W, hW, -, hi⟩ := w859302 (τ := Unit) h fun _ => hw
  exact ⟨W (), hW, fun i => (hi i).comp (measurable_pi_apply ()) measurable_id⟩
theorem w069119 {Z : σ → w453644} (h : ∀ α i, Loc (Z α i)) {w : τ → ℕ → ℝ} (hw : ∀ β, R.w300071
    (w β)) :
    ∃ W : τ → w453644, R.v490046 W w ∧
      (∀ i, ProbabilityTheory.IndepFun (fun ω β => W β i ω) (fun ω α => Z α i ω) w682678) ∧
      ∀ {ρ : Type} [Fintype ρ] (f : ρ → ℕ → (σ → ℤ) → ℤ) (y : ρ → ℕ → ℝ),
        R.v490046 (fun γ i ω => f γ i fun α => Z α i ω) y →
        R.v490046 (Sum.elim (fun γ i ω => f γ i fun α => Z α i ω) W) (Sum.elim y w) := by
  obtain ⟨W, hW, hm, hi⟩ := w859302 h hw
  refine ⟨W, hW, hi, fun {ρ} _ f y hY => ⟨fun a => a.rec hY.1 hW.1, fun a => a.rec hY.2.1 hW.2.1,
    hY.2.2.mono (fun i => w859181 _ _) fun i => ?_⟩⟩
  have mF : Measurable fun (v : σ → ℤ) γ => f γ i v := .of_discrete
  have w117776 : Measurable fun ω γ => f γ i fun α => Z α i ω := mF.comp (w628370 (h · i))
  have w487940 := w628370 (hW.1 · i)
  have := w095889 (w682678.map fun ω => (fun γ => f γ i fun α => Z α i ω, fun β => W β i ω))
    ((Measure.pi fun γ => w631431 (y γ i)).prod (Measure.pi fun β => w631431
        (w β i))) fun c x => Sum.elim c.1 c.2 x
  rw [w594725.w592048, Measure.map_map .of_discrete (w117776.prodMk w487940),
    (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map w117776.aemeasurable w487940.aemeasurable).1
      ((hi i).symm.comp mF measurable_id), hm i] at this
  refine le_trans (le_of_eq ?_) (this.trans ((w030967 _ _ _ _).trans_eq (by simp)))
  congr 2
  · funext ω x; cases x <;> rfl
  · funext x; cases x <;> rfl
private def w358444 (I : Finset v642603) : Subgroup w354531 where
  carrier := {k | ∀ ω, ∀ m ∈ I, k.1 ω m = ω m}
  one_mem' _ _ _ := rfl
  mul_mem' {_ k'} hk hk' ω m hm := (hk (k'.1 ω) m hm).trans (hk' ω m hm)
  inv_mem' {k} hk ω m hm := (hk (k.1.symm ω) m hm).symm.trans (congrFun (k.1.apply_symm_apply ω) m)

theorem w686907.v019644 {ι : Type} {H : ι → Set w675311} (h : w686907 H) (a : ι) :
    ∃ K : Subgroup w675311, (K : Set w675311) = H a := by
  obtain ⟨g, I, -, hH⟩ := h
  exact ⟨Subgroup.pi Set.univ fun i => (w358444 (I a i)).comap (MulAut.conj (g i)⁻¹).toMonoidHom,
      by
    rw [hH a]; ext k; simp [Subgroup.mem_pi, w358444]; exact Iff.rfl⟩
end w913560

end w357961.w075803
