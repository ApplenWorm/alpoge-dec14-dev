module

public import P.M88222

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace w357961.w080701.w499768
open w354910
section w993481
variable {T a : ℝ} [Fact (0 < T)]
theorem w713651 (L : Set C(AddCircle T, ℝ)) (hL : closure L = ⊤) {m : Measure ℝ}
    [IsFiniteMeasure m] (h : m (Ico a (a + T))ᶜ = 0) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ μ ∈ Ico a (a + T), |f μ| ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ ∈ L, ∫ μ, (f μ - θ μ) ^ 2 ∂m < ε := by
  set ν := m.map ((↑) : ℝ → AddCircle T)
  set F := AddCircle.liftIco T a f
  have hF : MemLp F 2 ν := .of_bound (hf.comp (measurable_subtype_coe.comp
    (AddCircle.measurableEquivIco T a).measurable)).aestronglyMeasurable C
    (ae_of_all _ fun x => hC _ (AddCircle.equivIco T a x).2)
  obtain ⟨g, hg, hg2⟩ := MemLp.exists_boundedContinuous_integral_rpow_sub_le two_pos
    (by simpa using hF) (ε := ε / 4) (by positivity)
  have hi : Integrable (fun x => (F x - g x) ^ 2) ν := (hF.sub (by simpa using hg2)).integrable_sq
  set N := ν.real univ
  set η := min 1 (ε / (8 * (N + 1)))
  have hη : 0 < η := by positivity
  obtain ⟨θ, hθ, hd⟩ := Metric.mem_closure_iff.1
    (by simp [hL] : g.toContinuousMap ∈ closure L) η hη
  refine ⟨θ, hθ, ?_⟩
  have w527486 : η ^ 2 * N ≤ ε / 8 := by
    have : η * (8 * (N + 1)) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith [min_le_left 1 (ε / (8 * (N + 1))), measureReal_nonneg (μ := ν) (s := univ)]
  simp_rw [Real.rpow_two, Real.norm_eq_abs, sq_abs] at hg
  calc ∫ μ, (f μ - θ μ) ^ 2 ∂m = ∫ x, (F x - θ x) ^ 2 ∂ν := by
        refine .trans ?_ (integral_map AddCircle.measurable_mk'.aemeasurable
          ((hF.aestronglyMeasurable.sub θ.continuous.aestronglyMeasurable).pow 2)).symm
        exact integral_congr_ae ((show ∀ᵐ μ ∂m, μ ∈ Ico a (a + T) from mem_ae_iff.2 h).mono
          fun μ hμ => by simp [F, AddCircle.liftIco_coe_apply hμ])
    _ ≤ ∫ x, (2 * (F x - g x) ^ 2 + 2 * η ^ 2) ∂ν := integral_mono_of_nonneg
        (ae_of_all _ fun _ => sq_nonneg _) ((hi.const_mul 2).add (integrable_const _))
        (ae_of_all _ fun x => by
          have := (ContinuousMap.dist_apply_le_dist x).trans_lt hd
          rw [Real.dist_eq, abs_lt] at this
          change -η < g x - θ x ∧ g x - θ x < η at this
          nlinarith [sq_nonneg (F x - g x - (g x - θ x))])
    _ < ε := by
        rw [integral_add (hi.const_mul 2) (integrable_const _), integral_const_mul,
          integral_const, smul_eq_mul]
        nlinarith
end w993481
variable {p : ℕ} (R : w354910 (p := p) → w354910 (p := p) → Prop)
def v208099 (θ : ℝ → ℝ) : Prop := ∃ γ γ', R γ γ' ∧ ∀ μ ∈ Ico (1 : ℝ) p, θ μ = γ.1 μ - γ'.1 μ
structure v556251 [Fact p.Prime] : Prop where
  add : ∀ γ γ' δ δ', R γ γ' → R δ δ' → R (γ.add δ) (γ'.add δ')
  smul : ∀ c γ γ', R γ γ' → R (γ.smul c) (γ'.smul c)
  neg : ∀ γ γ', R γ γ' → R γ' γ
  pos : ∀ γ γ', R γ γ' → R (γ.v412161 γ') (.const 0)
  one : R (.const 1) (.const 0)
  star : ∀ l, 0 < l → R ((const l).w929785.add (const l).w359030) (.const 0)
variable {R} [Fact p.Prime] (H : v556251 R) {θ θ' : ℝ → ℝ}
omit [Fact p.Prime] in
theorem v208099.congr (h : v208099 R θ) (e : ∀ μ ∈ Ico (1 : ℝ) p, θ' μ = θ μ) : v208099 R θ' :=
  let ⟨γ, γ', r, hθ⟩ := h; ⟨γ, γ', r, fun μ hμ => (e μ hμ).trans (hθ μ hμ)⟩
namespace v556251
include H
theorem w296842 (h : v208099 R θ) (h' : v208099 R θ') : v208099 R fun μ => θ μ + θ' μ :=
  let ⟨_, _, r, e⟩ := h; let ⟨_, _, r', e'⟩ := h'
  ⟨_, _, H.add _ _ _ _ r r', fun μ hμ => by simp [w354910.add, e μ hμ, e' μ hμ]; ring⟩
theorem w822614 (h : v208099 R θ) : v208099 R fun μ => -θ μ :=
  let ⟨γ, γ', r, e⟩ := h; ⟨γ', γ, H.neg _ _ r, fun μ hμ => by simp [e μ hμ]⟩
theorem w177454 (c : ℝ≥0) (h : v208099 R θ) : v208099 R fun μ => c * θ μ :=
  let ⟨_, _, r, e⟩ := h; ⟨_, _, H.smul c _ _ r, fun μ hμ => by simp [w354910.smul, e μ hμ]; ring⟩
theorem w554532 (c : ℝ) (h : v208099 R θ) : v208099 R fun μ => c * θ μ := by
  rcases le_total 0 c with hc | hc
  · exact (H.w177454 c.toNNReal h).congr fun μ _ => by simp [hc]
  · exact (H.w177454 (-c).toNNReal (H.w822614 h)).congr fun μ _ => by simp [hc]
theorem w793106 (h : v208099 R θ) : v208099 R fun μ => max (θ μ) 0 := by
  obtain ⟨γ, γ', r, e⟩ := h
  exact ⟨_, _, H.pos _ _ r, fun μ hμ => by simp [w354910.v412161, w354910.const, NNReal.coe_sub_def, e μ hμ]⟩
theorem w739131 (h : v208099 R θ) (h' : v208099 R θ') : v208099 R fun μ => max (θ μ) (θ' μ) :=
  (H.w296842 (H.w793106 (H.w296842 h (H.w822614 h'))) h').congr fun μ _ => by
    simp [← max_add_add_right]
theorem w968009 (h : v208099 R θ) (h' : v208099 R θ') : v208099 R fun μ => min (θ μ) (θ' μ) :=
  (H.w822614 (H.w739131 (H.w822614 h) (H.w822614 h'))).congr fun μ _ => by simp [max_neg_neg]
theorem w704601 (c : ℝ) : v208099 R fun _ => c :=
  (H.w554532 c (θ := fun _ => 1) ⟨_, _, H.one, fun μ _ => by simp [w354910.const]⟩).congr
    fun μ _ => by simp
theorem w674988 {l : ℝ} (hl : 0 < l) : v208099 R (w057002 p l) := by
  refine ⟨_, _, H.star l.toNNReal (by simpa), fun μ hμ => ?_⟩
  have := hl.le.trans (w362514 (p := p) hl (one_pos.trans_le hμ.1)).1
  simp [w354910.add, w354910.w929785, w354910.w359030, w354910.v412161, w354910.v365686, w354910.smul, w354910.const, w057002,
    NNReal.coe_sub_def, hl.le, max_eq_left this]
  rw [← max_zero_add_max_neg_zero_eq_abs_self, add_comm]; congr 2 <;> ring
end v556251
instance w301631 : Fact (0 < (p : ℝ) - 1) := ⟨sub_pos.2 w459553⟩
def w175524 {l : ℝ} (hl : 0 ≤ l) : C(AddCircle ((p : ℝ) - 1), ℝ) :=
  ⟨AddCircle.liftIco ((p : ℝ) - 1) 1 (w057002 p l), AddCircle.liftIco_continuous
    (by rw [add_sub_cancel, w057002, w057002, ← w060304 one_pos hl, mul_one])
    ((w290933 hl).mono fun _ hμ => one_pos.trans_le hμ.1)⟩
theorem w936810 {l μ : ℝ} (hl : 0 ≤ l) (hμ : μ ∈ Ico (1 : ℝ) p) :
    w175524 (p := p) hl μ = w057002 p l μ :=
  show AddCircle.liftIco _ 1 (w057002 p l) μ = _ from
    AddCircle.liftIco_coe_apply (by rwa [add_sub_cancel])
theorem w898670 {μ ν : ℝ} (hμ : μ ∈ Ico (1 : ℝ) p) (hν : ν ∈ Ico (1 : ℝ) p) :
    w057002 p (2 * μ / (p + 1)) ν = 0 ↔ ν = μ := by
  have hp : (1 : ℝ) < p := w459553
  have w221587 : 0 < ν := lt_of_lt_of_le one_pos hν.1
  have hl : 0 < 2 * μ / (p + 1) := by have := hμ.1; positivity
  have hmid : ((p : ℝ) + 1) * (2 * μ / (p + 1)) / 2 = μ := by field_simp
  rw [w057002, hmid, abs_eq_zero, sub_eq_zero]
  constructor
  · intro h
    rw [w404608 hl] at h
    set n := ⌈Real.logb p (2 * μ / (p + 1) / ν)⌉
    rcases lt_trichotomy n 0 with hn | hn | hn
    · have h1 : (p : ℝ) ^ n ≤ (p : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ hp.le (by omega)
      rw [zpow_neg_one] at h1
      have h2 : ν * (p : ℝ) ^ n ≤ ν * (p : ℝ)⁻¹ := mul_le_mul_of_nonneg_left h1 w221587.le
      have h3 : ν * (p : ℝ)⁻¹ < 1 := by rw [← div_eq_mul_inv, div_lt_one (by linarith)]; exact hν.2
      linarith [hμ.1]
    · rw [hn, zpow_zero, mul_one] at h; exact h.symm
    · have h1 : (p : ℝ) ^ (1 : ℤ) ≤ (p : ℝ) ^ n := zpow_le_zpow_right₀ hp.le (by omega)
      rw [zpow_one] at h1
      have h2 : 1 * (p : ℝ) ≤ ν * (p : ℝ) ^ n := mul_le_mul hν.1 h1 (by linarith) w221587.le
      linarith [hμ.2]
  · rintro rfl
    refine (w924131 hl ?_ ?_).symm
    · rw [div_le_iff₀ (by linarith)]; nlinarith
    · rw [← mul_div_assoc, lt_div_iff₀ (by linarith)]; nlinarith
theorem v556251.v577747 (H : v556251 R) :
    closure {θ : C(AddCircle ((p : ℝ) - 1), ℝ) | v208099 R fun μ => θ μ} = ⊤ := by
  refine ContinuousMap.sublattice_closure_eq_top _ ⟨0, (H.w704601 0).congr fun _ _ => rfl⟩
    (fun f hf g hg => (H.w968009 hf hg).congr fun _ _ => rfl)
    (fun f hf g hg => (H.w739131 hf hg).congr fun _ _ => rfl) fun v x y => ?_
  have lift (x : AddCircle ((p : ℝ) - 1)) : ∃ μ ∈ Ico (1 : ℝ) p, (μ : AddCircle _) = x :=
    ⟨_, by simpa using (AddCircle.equivIco _ 1 x).2, (AddCircle.equivIco _ 1).symm_apply_apply x⟩
  obtain ⟨μ, hμ, rfl⟩ := lift x
  obtain ⟨ν, hν, rfl⟩ := lift y
  have hl : 0 < 2 * μ / (p + 1) := by have := hμ.1; positivity
  set G := w175524 (p := p) hl.le
  by_cases e : ν = μ
  · exact ⟨.const _ (v μ), (H.w704601 _).congr fun _ _ => rfl, rfl, by simp [e]⟩
  have hG : G ν ≠ 0 := by rw [w936810 _ hν]; exact mt (w898670 hμ hν).1 e
  refine ⟨.const _ (v μ) + ((v ν - v μ) / G ν) • G, (H.w296842 (H.w704601 (v μ)) (H.w554532
    ((v ν - v μ) / G ν) (H.w674988 hl))).congr fun z hz => by simp [G, w936810 _ hz], ?_, ?_⟩
  · simp [G, w936810 _ hμ, (w898670 hμ hμ).2 rfl]
  · simp [hG]
theorem v556251.w409602 (H : v556251 R) {m : Measure ℝ} [IsFiniteMeasure m]
    (h : m (Ico 1 (p : ℝ))ᶜ = 0) (γ γ' : w354910 (p := p)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ δ', R δ δ' ∧ ∫ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 ∂m < ε := by
  obtain ⟨C, hC⟩ := γ.2.2
  obtain ⟨C', hC'⟩ := γ'.2.2
  obtain ⟨θ, ⟨δ, δ', r, e⟩, hθ⟩ := w713651 (a := 1) _ H.v577747
    (by rwa [add_sub_cancel]) (γ.2.1.coe_nnreal_real.sub γ'.2.1.coe_nnreal_real)
    (C := C + C') (fun μ hμ => by
      rw [add_sub_cancel] at hμ
      have := NNReal.coe_le_coe.2 (hC ⟨μ, hμ, rfl⟩)
      have := NNReal.coe_le_coe.2 (hC' ⟨μ, hμ, rfl⟩)
      simp only [Pi.sub_apply, abs_le]; constructor <;> linarith [(γ.1 μ).2, (γ'.1 μ).2]) hε
  refine ⟨δ, δ', r, (integral_congr_ae ?_).trans_lt hθ⟩
  filter_upwards [(mem_ae_iff.2 h : ∀ᵐ μ ∂m, μ ∈ Ico 1 (p : ℝ))] with μ hμ
  simp [show θ μ = _ from e μ hμ]
end w357961.w080701.w499768
