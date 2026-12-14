module

public import P.M48627

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w560912.Flat
open w903466
variable {L : Type*} [w694147 L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Φ : Flat L ν}
  {f g h : Ω → ℝ} {x y z : w560912 L} {A B : Set Ω} {S T : L}

theorem w803044 (hx : Φ.Rep f x) : w225675 x ^ 2 = ∫ ω, f ω ^ 2 ∂ν := by
  rw [← w206583, Φ.w360990 hx hx]
  simp only [sq]

theorem w375710 (hx : Φ.Rep f x) (hy : Φ.Rep g y) : dist x y ^ 2 = ∫ ω, (f ω - g ω) ^ 2 ∂ν := by
  have i₁ := (Φ.memLp hx).integrable_sq
  have i₂ := (Φ.memLp hy).integrable_sq
  have i₃ : Integrable (fun ω => 2 * (f ω * g ω)) ν := ((Φ.memLp hx).integrable_mul (Φ.memLp hy)).const_mul 2
  have i₄ : Integrable (fun ω => f ω ^ 2 + g ω ^ 2) ν := i₁.add i₂
  rw [v758105, w803044 hx, w803044 hy, Φ.w360990 hx hy, ← integral_add i₁ i₂, ← integral_const_mul,
    ← integral_sub i₄ i₃]
  congr 1
  ext ω
  ring

theorem v633342 (hx : Φ.Rep f x) (hy : Φ.Rep f y) : x = y := by
  simpa using w375710 hx hy

theorem v665726 (Φ : Flat L ν) : Φ.Rep (fun _ => 0) 0 := by
  obtain ⟨x, hx⟩ := Φ.ex (f := fun _ => 0) measurable_const MemLp.zero'
  simpa using Φ.smul 0 hx

theorem w571808 (Φ : Flat L ν) : ν.real univ = v296260 L := by
  rw [← w501527 0, Φ.law Φ.v665726, map_measureReal_apply measurable_const .univ, preimage_univ]

theorem w997185 (hx : Φ.Rep f x) (a : ℝ) : val (x.step a) = ν.real (f ⁻¹' Ici a) := by
  rw [← w212221, Φ.law hx, map_measureReal_apply (Φ.w766448 hx) measurableSet_Ici]

theorem w358507 (hx : Φ.Rep f x) {F : ℝ → ℝ} (hF : Measurable F) : ∫ t, F t ∂x.v008408 = ∫ ω, F (f ω) ∂ν := by
  rw [Φ.law hx, integral_map (Φ.w766448 hx).aemeasurable hF.aestronglyMeasurable]

theorem w664658 (hx : Φ.Rep f x) {F : ℝ → ℝ} (hF : Measurable F) :
    Integrable F x.v008408 ↔ Integrable (fun ω => F (f ω)) ν := by
  rw [Φ.law hx, integrable_map_measure hF.aestronglyMeasurable (Φ.w766448 hx).aemeasurable]
  rfl

structure w820043 (Φ : Flat L ν) (A : Set Ω) (S : L) : Prop where
  w766448 : MeasurableSet A
  rep : Φ.Rep (A.indicator 1) (v777704 S)

theorem w820043.w360990 (hS : Φ.w820043 A S) (hx : Φ.Rep f x) : w530770 (v777704 S) x = ∫ ω in A, f ω ∂ν := by
  rw [Φ.w360990 hS.rep hx, ← integral_indicator hS.w766448]
  simp only [← indicator_mul_left, Pi.one_apply, one_mul]

theorem w820043.v709744 (hS : Φ.w820043 A S) (hT : Φ.w820043 B T) : val (S ⊓ T) = ν.real (A ∩ B) := by
  rw [← w229852, hS.w360990 hT.rep, integral_indicator_one hT.w766448, measureReal_restrict_apply hT.w766448, inter_comm]

theorem w820043.v994837 (hS : Φ.w820043 A S) : val S = ν.real A := by simpa using hS.v709744 hS

theorem w820043.mono (hS : Φ.w820043 A S) (hT : Φ.w820043 B T) (h : A ⊆ B) : S ≤ T :=
  inf_eq_left.1 (w919496.w088851 inf_le_left (by rw [hS.v709744 hT, inter_eq_left.2 h, hS.v994837]))

variable [IsFiniteMeasure ν]
theorem w380268 (Φ : Flat L ν) (hA : MeasurableSet A) : ∃ S, Φ.w820043 A S := by
  obtain ⟨x, hx⟩ := Φ.ex (measurable_one.indicator hA) ((memLp_const (1 : ℝ)).indicator hA)
  refine ⟨x.step 1, hA, ?_⟩
  have one : ∀ {a : ℝ}, 0 < a → a ≤ 1 → A.indicator (1 : Ω → ℝ) ⁻¹' Ici a = A := fun h₀ h₁ => by
    ext ω
    by_cases hω : ω ∈ A <;> simp [hω, h₀, h₁]
  have range : ∀ ω, A.indicator (1 : Ω → ℝ) ω ∈ Icc (0 : ℝ) 1 := fun ω => by by_cases hω : ω ∈ A <;> simp [hω]
  convert hx
  ext1
  funext a
  rcases le_or_gt a 0 with h₀ | h₀
  · rw [w810909 _ h₀, eq_comm]
    refine w694147.w614521 ?_
    rw [w997185 hx, eq_univ_of_forall (s := _ ⁻¹' Ici a) fun ω => h₀.trans (range ω).1, Φ.w571808]
  rcases le_or_gt a 1 with h₁ | h₁
  · rw [w429276 _ h₀ h₁]
    exact w919496.w088851 (x.anti h₁) (by rw [w997185 hx, w997185 hx, one h₀ h₁, one one_pos le_rfl])
  · rw [w768250 _ h₁, eq_comm]
    refine w694147.w974805 ?_
    rw [w997185 hx, eq_empty_of_forall_notMem (s := _ ⁻¹' Ici a) fun ω hω => ((range ω).2.trans_lt h₁).not_ge hω,
      measureReal_empty]

theorem w820043.v467638 (hS : Φ.w820043 A S) (hT : Φ.w820043 B T) : Φ.w820043 (A ∩ B) (S ⊓ T) := by
  obtain ⟨U, hU⟩ := Φ.w380268 (hS.w766448.inter hT.w766448)
  rwa [← w919496.w088851 (le_inf (hU.mono hS inter_subset_left) (hU.mono hT inter_subset_right))
    (by rw [hS.v709744 hT, hU.v994837])]

theorem w820043.v479243 (hS : Φ.w820043 A S) (hT : Φ.w820043 B T) : Φ.w820043 (A ∪ B) (S ⊔ T) := by
  obtain ⟨U, hU⟩ := Φ.w380268 (hS.w766448.union hT.w766448)
  have w391512 := w919496.w391512 S T
  rw [hS.v709744 hT, hS.v994837, hT.v994837, ← measureReal_union_add_inter hT.w766448, ← hU.v994837] at w391512
  rwa [w919496.w088851 (sup_le (hS.mono hU subset_union_left) (hT.mono hU subset_union_right))
    (by linarith)]

theorem w379873 (hx : Φ.Rep f x) (a : ℝ) : Φ.w820043 (f ⁻¹' Ici a) (x.step a) := by
  obtain ⟨S, hS⟩ := Φ.w380268 (Φ.w766448 hx measurableSet_Ici)
  have int : Integrable f ν := (Φ.memLp hx).integrable one_le_two
  have i₁ : Integrable (fun p : ℝ × ℝ => max (p.2 - a) 0) (w663959 (v777704 S) x) :=
    ((w495244 _ _).sub (integrable_const a)).pos_part
  have i₂ : Integrable (fun p : ℝ × ℝ => a * p.1) (w663959 (v777704 S) x) := (w811940 _ _).const_mul a
  have i₃ : Integrable (fun p : ℝ × ℝ => p.1 * p.2 - a * p.1) (w663959 (v777704 S) x) :=
    (w074202 _ _).sub i₂
  have e₁ : ∫ p, max (p.2 - a) 0 ∂w663959 (v777704 S) x = ∫ ω in f ⁻¹' Ici a, (f ω - a) ∂ν := by
    rw [← integral_map (f := fun t => max (t - a) 0) measurable_snd.aemeasurable (by fun_prop), w362420,
      w358507 hx (by fun_prop), ← integral_indicator hS.w766448]
    congr 1
    ext ω
    by_cases hω : a ≤ f ω
    · rw [indicator_of_mem (s := f ⁻¹' Ici a) hω, max_eq_left (sub_nonneg.2 hω)]
    · rw [indicator_of_notMem (s := f ⁻¹' Ici a) hω, max_eq_right (sub_nonpos.2 (not_le.1 hω).le)]
  have e₂ : ∫ p, (p.1 * p.2 - a * p.1) ∂w663959 (v777704 S) x = ∫ ω in f ⁻¹' Ici a, (f ω - a) ∂ν := by
    rw [integral_sub (w074202 _ _) i₂, integral_const_mul, ← w560912.w360990, ← w858248, w489059,
      hS.w360990 hx, hS.v994837, integral_sub int.integrableOn (integrable_const a).integrableOn, setIntegral_const,
      smul_eq_mul, mul_comm]
  have range : ∀ᵐ p ∂w663959 (v777704 S) x, p.1 ∈ Icc (0 : ℝ) 1 := by
    refine ae_of_ae_map measurable_fst.aemeasurable ?_
    rw [w687610, Φ.law hS.rep]
    refine (ae_map_iff (Φ.w766448 hS.rep).aemeasurable measurableSet_Icc).2 (ae_of_all _ fun ω => ?_)
    by_cases hω : ω ∈ f ⁻¹' Ici a <;> simp only [hω, indicator_of_mem, indicator_of_notMem, not_false_eq_true] <;> simp
  have le : (fun p : ℝ × ℝ => p.1 * p.2 - a * p.1) ≤ᵐ[w663959 (v777704 S) x] fun p => max (p.2 - a) 0 :=
    range.mono fun p hp => by
      nlinarith [mul_nonneg hp.1 (sub_nonneg.2 (le_max_left (p.2 - a) 0)),
        mul_nonneg (sub_nonneg.2 hp.2) (le_max_right (p.2 - a) 0)]
  have sub : Ici (1 : ℝ) ×ˢ (univ : Set ℝ) ≤ᵐ[w663959 (v777704 S) x] Ici (1 : ℝ) ×ˢ Ici a := by
    filter_upwards [range, (integral_eq_iff_of_ae_le i₃ i₁ le).1 (e₂.trans e₁.symm)] with p hp eq mem
    have one : p.1 = 1 := le_antisymm hp.2 mem.1
    rw [one] at eq
    exact ⟨mem.1, mem_Ici.2 (by linarith [le_max_right (p.2 - a) 0])⟩
  have below : S ≤ x.step a := inf_eq_left.1 (w919496.w088851 inf_le_left (by
    have := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)
    rwa [← Measure.real, ← Measure.real, w076839, w229428, w470132] at this))
  rwa [← w919496.w088851 below (by rw [w997185 hx, hS.v994837])]

theorem w468427 (hx : Φ.Rep f x) (hy : Φ.Rep g y) : w663959 x y = ν.map fun ω => (f ω, g ω) :=
  w562734 _ _ fun a b => by
    rw [map_measureReal_apply ((Φ.w766448 hx).prodMk (Φ.w766448 hy)) (measurableSet_Ici.prod measurableSet_Ici),
      (w379873 hx a).v709744 (w379873 hy b)]
    rfl

theorem w396899 (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z)
    (inf : ∀ a b, 0 ≤ w530770 (v777704 (y.step a ⊓ z.step b)) x) (sup : ∀ a b, 0 ≤ w530770 (v777704 (y.step a ⊔ z.step b)) x)
    (hy0 : ∀ a, w530770 (v777704 (y.step a)) x = 0) (w333658 : ∀ b, w530770 (v777704 (z.step b)) x = 0) {F : ℝ × ℝ → ℝ}
    (hF : Measurable F) (w318804 : Integrable (fun ω => f ω * F (g ω, h ω)) ν) : ∫ ω, f ω * F (g ω, h ω) ∂ν = 0 := by
  have int : Integrable f ν := (Φ.memLp hx).integrable one_le_two
  refine w653511 (Φ.w766448 hx) int ((Φ.w766448 hy).prodMk (Φ.w766448 hz)) (fun a b => ?_) hF w318804
  have w537118 := w379873 hy a
  have w582664 := w379873 hz b
  have h₁ := inf a b
  have h₂ := sup a b
  have h₃ := hy0 a
  have h₄ := w333658 b
  rw [(w537118.v467638 w582664).w360990 hx] at h₁
  rw [(w537118.v479243 w582664).w360990 hx] at h₂
  rw [w537118.w360990 hx] at h₃
  rw [w582664.w360990 hx] at h₄
  have w391512 := Measure.restrict_union_add_inter (μ := ν) (g ⁻¹' Ici a) w582664.w766448
  have := congrArg (fun m => ∫ ω, f ω ∂m) w391512
  simp only [integral_add_measure int.integrableOn int.integrableOn] at this
  change ∫ ω in g ⁻¹' Ici a ∩ h ⁻¹' Ici b, f ω ∂ν = 0
  linarith

theorem w903528 (hx : Φ.Rep f x) (hy : Φ.Rep g y) (a : ℝ) : w848562 x y a = ∫ ω in g ⁻¹' Ici a, f ω ^ 2 ∂ν := by
  rw [w848562, w468427 hx hy, setIntegral_map (MeasurableSet.univ.prod measurableSet_Ici) (by fun_prop)
    ((Φ.w766448 hx).prodMk (Φ.w766448 hy)).aemeasurable]
  simp [mk_preimage_prod]

theorem w981332 (hx : Φ.Rep f x) (hy : Φ.Rep g y) (c : ℝ≥0) (a : ℝ) : w848562 (c • x) y a = c ^ 2 * w848562 x y a := by
  simp only [w903528 (Φ.smul c hx) hy, w903528 hx hy, mul_pow, integral_const_mul]

theorem w093681 (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z) (a : ℝ)
    (h0 : ∫ ω in h ⁻¹' Ici a, f ω * g ω ∂ν = 0) : w848562 (x ⊞₂ y) z a = w848562 x z a + w848562 y z a := by
  have i₁ := (Φ.memLp hx).integrable_sq.integrableOn (s := h ⁻¹' Ici a)
  have i₂ := (Φ.memLp hy).integrable_sq.integrableOn (s := h ⁻¹' Ici a)
  have i₃ : Integrable (fun ω => 2 * (f ω * g ω)) ν := ((Φ.memLp hx).integrable_mul (Φ.memLp hy)).const_mul 2
  have i₄ : IntegrableOn (fun ω => f ω ^ 2 + g ω ^ 2) (h ⁻¹' Ici a) ν := i₁.add i₂
  have e : ∀ ω, (f ω + g ω) ^ 2 = f ω ^ 2 + g ω ^ 2 + 2 * (f ω * g ω) := fun ω => by ring
  simp only [w903528 (Φ.add hx hy) hz, w903528 hx hz, w903528 hy hz, e]
  rw [integral_add i₄ i₃.integrableOn, integral_add i₁ i₂, integral_const_mul, h0, mul_zero, add_zero]

theorem w016690 (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z) (a : ℝ) :
    |√(w848562 x z a) - √(w848562 y z a)| ≤ dist x y := by
  have hA : MeasurableSet (h ⁻¹' Ici a) := Φ.w766448 hz measurableSet_Ici
  have cut : ∀ {f x}, Φ.Rep f x → ∃ u, Φ.Rep ((h ⁻¹' Ici a).indicator f) u ∧ √(w848562 x z a) = w225675 u := fun hx => by
    obtain ⟨u, hu⟩ := Φ.ex ((Φ.w766448 hx).indicator hA) ((Φ.memLp hx).indicator hA)
    refine ⟨u, hu, ?_⟩
    rw [← Real.sqrt_sq (w603083 u), w803044 hu, w903528 hx hz, ← integral_indicator hA]
    simp only [sq, ← indicator_mul_left, ← indicator_mul_right, indicator_indicator, inter_self]
  obtain ⟨u, hu, w012213⟩ := cut hx
  obtain ⟨v, w573381, ev⟩ := cut hy
  rw [w012213, ev]
  refine (abs_dist_sub_le u v 0).trans ((sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_)
  rw [w375710 hu w573381, w375710 hx hy]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) ((Φ.memLp hx).sub (Φ.memLp hy)).integrable_sq
    (ae_of_all _ fun ω => ?_)
  by_cases hω : ω ∈ h ⁻¹' Ici a
  · simp only [indicator_of_mem hω, le_refl]
  · simpa only [indicator_of_notMem hω, sub_self, zero_pow two_ne_zero] using sq_nonneg _

theorem w668475 (hx : Φ.Rep f x) (hy : Φ.Rep g y) {c : ℝ} (hc : ∀ a, w848562 x y a = val (y.step a) * c)
    {F : ℝ → ℝ} (hF : Measurable F) (i₁ : Integrable (fun ω => f ω ^ 2 * F (g ω)) ν)
    (i₂ : Integrable (fun ω => F (g ω)) ν) : ∫ ω, f ω ^ 2 * F (g ω) ∂ν = c * ∫ ω, F (g ω) ∂ν := by
  have int := (Φ.memLp hx).integrable_sq
  have := w653511 (f := fun ω => f ω ^ 2 - c) (G := fun ω => (g ω, g ω))
    (((Φ.w766448 hx).pow_const 2).sub_const c) (int.sub (integrable_const c)) ((Φ.w766448 hy).prodMk (Φ.w766448 hy))
    (fun a b => ?_) (hF.comp measurable_fst) (by simp only [sub_mul]; exact i₁.sub (i₂.const_mul c))
  · simp only [sub_mul, Function.comp_apply] at this
    rwa [integral_sub i₁ (i₂.const_mul c), integral_const_mul, sub_eq_zero] at this
  · rw [mk_preimage_prod, ← preimage_inter, Ici_inter_Ici,
      integral_sub int.integrableOn (integrable_const c).integrableOn, ← w903528 hx hy, hc, setIntegral_const,
      w997185 hy, smul_eq_mul, sub_self]

end w357961.w560912.Flat
