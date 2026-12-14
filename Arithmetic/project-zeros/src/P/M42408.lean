module

public import P.M63332
public import P.M58880
public import P.M54108
public import P.M56117
public import P.M28431
public import P.M01728
public import P.M69340

@[expose] public section

namespace w883580

open Real MeasureTheory Filter Topology

theorem w015027 {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    ∃ L : NNReal, LipschitzOnWith L (w356871 a α) (Set.Ici 0) := by
  obtain ⟨L, hL⟩ := w364145 ha ha' hα hα'
  exact w962179 (fun k => by fin_cases k <;> norm_num) hL

theorem w663701 :
    ∃ L : NNReal, LipschitzOnWith L w630800 (Set.Ici 0) := by
  obtain ⟨L, hL⟩ := w817822
  exact w962179 (fun k => by fin_cases k <;> norm_num) hL

theorem w676788 {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0))
    (hg : IntegrableOn g (Set.Ioi 0)) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hle : ∀ t ≥ t₀, ‖f t‖ ≤ g t) :
    IntegrableOn f (Set.Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi ht₀]
  refine IntegrableOn.union ?_ ?_
  · exact ((hf.mono Set.Icc_subset_Ici_self).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  · refine Integrable.mono' (hg.mono_set (Set.Ioi_subset_Ioi ht₀))
      ((hf.mono fun t ht => ?_).aestronglyMeasurable measurableSet_Ioi) ?_
    · exact le_of_lt (lt_of_le_of_lt ht₀ ht)
    · exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht => hle t (le_of_lt ht)

theorem w409637 {Γ : Type*} [Fintype Γ] [Nonempty Γ] {sh : Γ → ℕ → ℝ}
    (w800729 : w909312 sh) {𝒬 : Set ℕ} (w384668 : w812585 𝒬) {δ : ℝ} (hδ : 0 < δ) (w472162 : δ ≤ 1 / 2)
    (h : w238839 sh 𝒬 δ) (c : Γ) :
    ∃ ℓ : ℝ, ∀ σ < δ, IntegrableOn
      (fun t => |w356871 (sh c) (1 / Fintype.card Γ) t - ℓ| * rexp (σ * t))
        (Set.Ioi 0) := by
  classical
  have hn : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 Fintype.card_pos
  have hn1 : (1 : ℝ) ≤ Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  have hα : (0 : ℝ) ≤ 1 / Fintype.card Γ := by positivity
  have hα' : (1 : ℝ) / Fintype.card Γ ≤ 1 := by
    rw [div_le_one hn]
    exact hn1
  set S : Γ → ℝ → ℝ := fun c => w356871 (sh c) (1 / Fintype.card Γ) with w677583
  set E := w356871 (fun p => if p.Prime then 1 - ∑ c, sh c p else 0) 0 with hE
  choose w164282 w147088 using fun c => w015027 (w800729.1 c) (w800729.v815630 c) hα hα'
  obtain ⟨w528174, w862522⟩ := w663701
  have w733795 := w372340 w800729 w384668 hδ w472162 h
  obtain ⟨w046085, w730413⟩ := w583970 hδ w472162 w733795
  obtain ⟨C₀, hC₀⟩ := w347169 w862522 (by linarith : (0 : ℝ) ≤ δ / 2)
    (w730413 (δ / 2) (by linarith))
  obtain ⟨m, C₁, hC₁⟩ := w212802 (fun p => (w800729.v528200 p).1)
    (fun p => (w800729.v528200 p).2) w800729.w936108
  have hT : ∀ t, 0 ≤ t → ∑ c, S c t = w630800 t - E t := fun t ht => by
    rw [w180715 w800729 ht]
    ring
  have w739297 : ∀ t, 1 ≤ t →
      |∑ c, S c t - (w046085 - m)| ≤ |w630800 t - w046085| + |C₁| * (t * rexp (-t)) := by
    intro t ht
    rw [hT t (by linarith)]
    have h2 := hC₁ t ht
    have h3 : C₁ * t * rexp (-t) ≤ |C₁| * (t * rexp (-t)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self _)
        (mul_nonneg (by linarith) (Real.exp_pos _).le)
    calc |w630800 t - E t - (w046085 - m)| = |(w630800 t - w046085) - (E t - m)| := by
          ring_nf
      _ ≤ |w630800 t - w046085| + |E t - m| := abs_sub _ _
      _ ≤ |w630800 t - w046085| + |C₁| * (t * rexp (-t)) := by linarith
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, ∀ t, 1 ≤ t → |∑ c, S c t - (w046085 - m)| ≤ C₂ * rexp (-(δ / 4) * t) := by
    refine ⟨|C₀| + |C₁| * (1 / (1 - δ / 4)), fun t ht => (w739297 t ht).trans ?_⟩
    have h1 := hC₀ t (by linarith)
    have a1 : C₀ * rexp (-(δ / 2 / 2) * t) ≤ |C₀| * rexp (-(δ / 4) * t) := by
      rw [show δ / 2 / 2 = δ / 4 by ring]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
    have h3 : t * rexp (-t) ≤ 1 / (1 - δ / 4) * rexp (-(δ / 4) * t) := by
      have hm := w491361.w461033 (δ := 1 - δ / 4) (t := t) (by linarith)
      have e : rexp (-t) = rexp (-(1 - δ / 4) * t) * rexp (-(δ / 4) * t) := by
        rw [← Real.exp_add]
        ring_nf
      rw [e, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
    have a2 : |C₁| * (t * rexp (-t)) ≤ |C₁| * (1 / (1 - δ / 4)) * rexp (-(δ / 4) * t) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    nlinarith [a1, a2, h1]
  obtain ⟨A, hA1, w974735⟩ := w238839.w043297 w800729 (by linarith) h
  have hshift : ∀ c, ∀ B : ℝ, ∃ C : ℝ, ∀ᶠ t : ℝ in atTop, ∀ q ∈ 𝒬, rexp (A * t) ≤ q →
      (q : ℝ) ≤ rexp (B * t) → |S c (t + Real.log q) - S c t| ≤ C * rexp (-(δ / 4) * t) := by
    intro c B
    obtain ⟨C, hC⟩ := w974735 B
    refine ⟨|C| * Fintype.card Γ + 2 * |C₂|, ?_⟩
    filter_upwards [hC, eventually_ge_atTop (1 : ℝ)] with t ht w038255 q hq w004919 w713750
    have w142431 : 0 ≤ Real.log q := Real.log_natCast_nonneg q
    have w821551 := fun c' => ht q hq w004919 w713750 c'
    have w554030 : rexp (-δ * t) ≤ rexp (-(δ / 4) * t) := Real.exp_le_exp.2 (by nlinarith)
    have w319856 : rexp (-(δ / 4) * (t + Real.log q)) ≤ rexp (-(δ / 4) * t) :=
      Real.exp_le_exp.2 (by nlinarith)
    have w857782 := abs_le.1 (hC₂ t w038255)
    have w944431 := abs_le.1 (hC₂ (t + Real.log q) (by linarith))
    have w335417 := Finset.add_sum_erase Finset.univ
      (fun c' => S c' (t + Real.log q) - S c' t) (Finset.mem_univ c)
    have hsum : ∑ c', (S c' (t + Real.log q) - S c' t) =
        (∑ c', S c' (t + Real.log q) - (w046085 - m)) - (∑ c', S c' t - (w046085 - m)) := by
      rw [Finset.sum_sub_distrib]
      ring
    have w220781 : ∑ c' ∈ Finset.univ.erase c, (S c' (t + Real.log q) - S c' t) ≤
        Fintype.card Γ * (|C| * rexp (-δ * t)) := by
      calc _ ≤ ∑ c' ∈ Finset.univ.erase c, |C| * rexp (-δ * t) :=
            Finset.sum_le_sum fun c' _ => (w821551 c').trans
              (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
        _ ≤ ∑ _c' : Γ, |C| * rexp (-δ * t) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              fun _ _ _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have f1 : C₂ * rexp (-(δ / 4) * t) ≤ |C₂| * rexp (-(δ / 4) * t) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
    have f2 : C₂ * rexp (-(δ / 4) * (t + Real.log q)) ≤ |C₂| * rexp (-(δ / 4) * t) :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_left w319856 (abs_nonneg _))
    have w207706 : Fintype.card Γ * (|C| * rexp (-δ * t)) ≤
        |C| * Fintype.card Γ * rexp (-(δ / 4) * t) := by
      have := mul_le_mul_of_nonneg_left w554030 (mul_nonneg (abs_nonneg C) hn.le)
      linarith
    have w816711 : C * rexp (-δ * t) ≤ |C| * Fintype.card Γ * rexp (-(δ / 4) * t) := by
      have g1 : C * rexp (-δ * t) ≤ |C| * rexp (-(δ / 4) * t) :=
        (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
          (mul_le_mul_of_nonneg_left w554030 (abs_nonneg _))
      have g2 : |C| * rexp (-(δ / 4) * t) ≤ |C| * Fintype.card Γ * rexp (-(δ / 4) * t) := by
        have := mul_le_mul_of_nonneg_left hn1 (mul_nonneg (abs_nonneg C) (Real.exp_pos (-(δ / 4) * t)).le)
        linarith
      linarith
    have hc' := w821551 c
    rw [abs_le]
    constructor
    · nlinarith [w335417, hsum, w220781, f1, f2, w207706, w857782, w944431]
    · nlinarith [hc', w816711, abs_nonneg C₂, Real.exp_pos (-(δ / 4) * t)]
  have hlim : ∀ c, ∃ ℓ : ℝ, Tendsto (S c) atTop (𝓝 ℓ) := by
    intro c
    obtain ⟨ℓ, _, hℓ, _⟩ := w071328 (w147088 c) w384668 (by linarith : (0 : ℝ) < A)
      (by linarith : (0 : ℝ) < δ / 4) (hshift c)
    exact ⟨ℓ, hℓ⟩
  choose ℓ hℓ using hlim
  have w800715 : ∀ c, ∃ D : ℝ, ∀ᶠ t : ℝ in atTop, ℓ c - S c t ≤ D * rexp (-δ * t) := by
    intro c
    obtain ⟨B, hB⟩ := w384668.w950998 (by linarith : (0 : ℝ) < A)
    obtain ⟨C, hC⟩ := w974735 B
    refine w001227 (C := C) hδ (Real.log_pos one_lt_two) (hℓ c) ?_
    filter_upwards [tendsto_exp_atTop.eventually hB, hC, eventually_ge_atTop (1 : ℝ)]
      with t w371273 w763924 w038255
    obtain ⟨q, hq, w004919, w713750⟩ := w371273
    have eA : rexp t ^ A = rexp (A * t) := by rw [← Real.exp_mul, mul_comm]
    have eB : rexp t ^ B = rexp (B * t) := by rw [← Real.exp_mul, mul_comm]
    rw [eA] at w004919
    rw [eB] at w713750
    refine ⟨t + Real.log q, ?_, w763924 q hq w004919 w713750 c⟩
    have h2 : (2 : ℝ) ≤ q := by
      have := Real.add_one_le_exp (A * t)
      nlinarith
    have := Real.log_le_log (by norm_num) h2
    linarith
  choose D hD using w800715
  have w291107 : Tendsto (fun t => ∑ c, S c t) atTop (𝓝 (∑ c, ℓ c)) :=
    tendsto_finsetSum _ fun c _ => hℓ c
  have w421684 : Tendsto (fun t : ℝ => C₂ * rexp (-(δ / 4) * t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -(δ / 4) * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C₂
  have w988954 : Tendsto (fun t => ∑ c, S c t) atTop (𝓝 (w046085 - m)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun t => dist_nonneg) ?_ w421684
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [Real.dist_eq]
    exact hC₂ t ht
  have w420806 : ∑ c, ℓ c = w046085 - m := tendsto_nhds_unique w291107 w988954
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 (Filter.eventually_all.2 hD)
  set w063846 := ∑ c, |D c| with w378312
  have w307709 : 0 ≤ w063846 := Finset.sum_nonneg fun c _ => abs_nonneg _
  have hbound : ∀ t ≥ max t₁ 1, |S c t - ℓ c| ≤
      |w630800 t - w046085| + |C₁| * (t * rexp (-t)) + w063846 * rexp (-δ * t) := by
    intro t ht
    have w038255 : t₁ ≤ t := le_trans (le_max_left _ _) ht
    have w833424 : 1 ≤ t := le_trans (le_max_right _ _) ht
    have w058356 := ht₁ t w038255
    have hab : ∀ c', D c' * rexp (-δ * t) ≤ |D c'| * rexp (-δ * t) := fun c' =>
      mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
    have hle : |D c| * rexp (-δ * t) ≤ w063846 * rexp (-δ * t) :=
      mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun c' _ => abs_nonneg (D c')) (Finset.mem_univ c))
        (Real.exp_pos _).le
    have w335417 := Finset.add_sum_erase Finset.univ (fun c' => S c' t - ℓ c') (Finset.mem_univ c)
    have hsum : ∑ c', (S c' t - ℓ c') = ∑ c', S c' t - (w046085 - m) := by
      rw [Finset.sum_sub_distrib, w420806]
    have w220781 : -(∑ c' ∈ Finset.univ.erase c, (S c' t - ℓ c')) ≤ w063846 * rexp (-δ * t) := by
      rw [← Finset.sum_neg_distrib]
      calc _ ≤ ∑ c' ∈ Finset.univ.erase c, |D c'| * rexp (-δ * t) :=
            Finset.sum_le_sum fun c' _ => by linarith [w058356 c', hab c']
        _ ≤ ∑ c' : Γ, |D c'| * rexp (-δ * t) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              fun _ _ _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
        _ = w063846 * rexp (-δ * t) := by rw [w378312, Finset.sum_mul]
    have w553500 := abs_le.1 ((w739297 t w833424).trans le_rfl)
    have hk := abs_nonneg (w630800 t - w046085)
    have w821773 : 0 ≤ |C₁| * (t * rexp (-t)) :=
      mul_nonneg (abs_nonneg _) (mul_nonneg (by linarith) (Real.exp_pos _).le)
    rw [abs_le]
    constructor
    · linarith [w058356 c, hab c, hle]
    · linarith [w553500.2, w220781, w335417, hsum]
  refine ⟨ℓ c, fun σ hσ => ?_⟩
  have hcont : ContinuousOn (fun t => |S c t - ℓ c| * rexp (σ * t)) (Set.Ici 0) :=
    (((w147088 c).continuousOn.sub continuousOn_const).abs).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hσ1 : 0 < 1 - σ := by linarith
  have hg : IntegrableOn (fun t => |w630800 t - w046085| * rexp (σ * t) +
      |C₁| * (t * rexp (-((1 - σ) * t))) + w063846 * rexp (-(δ - σ) * t)) (Set.Ioi 0) :=
    ((w730413 σ hσ).add ((w379520 hσ1).const_mul _)).add
      ((exp_neg_integrableOn_Ioi 0 (by linarith : 0 < δ - σ)).const_mul _)
  refine w676788 hcont hg (le_trans zero_le_one (le_max_right t₁ 1))
    fun t ht => ?_
  have hb := hbound t ht
  have e1 : t * rexp (-t) * rexp (σ * t) = t * rexp (-((1 - σ) * t)) := by
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  have e2 : rexp (-δ * t) * rexp (σ * t) = rexp (-(δ - σ) * t) := by
    rw [← Real.exp_add]
    ring_nf
  have hpos := Real.exp_pos (σ * t)
  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos hpos]
  have := mul_le_mul_of_nonneg_right hb hpos.le
  calc |S c t - ℓ c| * rexp (σ * t) ≤
      (|w630800 t - w046085| + |C₁| * (t * rexp (-t)) + w063846 * rexp (-δ * t)) * rexp (σ * t) :=
        this
    _ = _ := by
      rw [add_mul, add_mul, mul_assoc |C₁|, e1, mul_assoc w063846, e2]

end w883580
