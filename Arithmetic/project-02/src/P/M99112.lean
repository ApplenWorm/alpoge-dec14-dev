import P.M64888
import P.M42428

noncomputable section

namespace w439130.w618655.w056094

open w893729 w893729.v010040
open Module w902588 NumberField w848704 Polynomial Val
open scoped NNReal Classical

theorem v296260 (N : ℕ) (α : ℝ) (hα : 0 ≤ α) (p : ℂ[X]) (c : ℂ) (ρ : ℝ) (hN : p.natDegree ≤ N) (hρ : 0 < ρ) :
    ENNReal.ofReal (Real.pi / 2 * ((1 / ((N : ℝ) + 1) / 2) ^ N) ^ α * ‖p.eval c‖ ^ α * ρ ^ 2) ≤
      ∫⁻ T in Metric.ball c ρ, ENNReal.ofReal (‖p.eval T‖ ^ α) := by
  set δ : ℝ := 1 / ((N : ℝ) + 1) with w930953
  have w522544 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [w930953, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have w168020 : (N : ℝ) * δ ^ 2 ≤ 1 / 4 := by
    rw [w930953, div_pow, one_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg ((N : ℝ) - 1)]
  set k : ℝ := δ / 2 with w082246
  have w532320 : 0 ≤ k := by positivity
  have w578897 : k ≤ 1 := by rw [w082246]; linarith
  set U : Set ℂ := ⋃ z ∈ p.roots.toFinset, Metric.ball z (δ * ρ) with hU
  set S : Set ℂ := Metric.ball c ρ \ U with w677583
  have hS : MeasurableSet S :=
    measurableSet_ball.diff (Finset.measurableSet_biUnion _ fun _ _ => measurableSet_ball)
  have hpi : ((NNReal.pi : NNReal) : ENNReal) = ENNReal.ofReal Real.pi := by
    rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  have hvol : ∀ (a : ℂ) (r : ℝ), 0 ≤ r →
      MeasureTheory.volume (Metric.ball a r) = ENNReal.ofReal (r ^ 2 * Real.pi) := by
    intro a r hr
    rw [Complex.volume_ball, hpi, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (by positivity)]
  have w167635 : ∀ T ∈ S, (k ^ N) ^ α * ‖p.eval c‖ ^ α ≤ ‖p.eval T‖ ^ α := by
    intro T hT
    rw [w677583, Set.mem_sdiff, hU] at hT
    obtain ⟨w236722, hTU⟩ := hT
    simp only [Set.mem_iUnion, Multiset.mem_toFinset, not_exists] at hTU
    have w965006 : ∀ z ∈ p.roots, k * ‖c - z‖ ≤ ‖T - z‖ := fun z hz =>
      w428326 c z T δ ρ w522544.le hδ1 (Metric.mem_ball.mp w236722)
        (fun h => hTU z hz (Metric.mem_ball.mpr h))
    have w728137 := w296712 p.roots T c k w532320 w965006
    have hcard : Multiset.card p.roots ≤ N :=
      (IsAlgClosed.card_roots_eq_natDegree (p := p)).le.trans hN
    have w844260 : k ^ N ≤ k ^ Multiset.card p.roots := pow_le_pow_of_le_one w532320 w578897 hcard
    have w137697 : k ^ N * ‖p.eval c‖ ≤ ‖p.eval T‖ := by
      rw [w609233 p c, w609233 p T, norm_mul, norm_mul]
      calc k ^ N * (‖p.leadingCoeff‖ * ‖(p.roots.map fun z => c - z).prod‖)
          ≤ k ^ Multiset.card p.roots *
              (‖p.leadingCoeff‖ * ‖(p.roots.map fun z => c - z).prod‖) :=
            mul_le_mul_of_nonneg_right w844260 (by positivity)
        _ = ‖p.leadingCoeff‖ *
              (k ^ Multiset.card p.roots * ‖(p.roots.map fun z => c - z).prod‖) := by ring
        _ ≤ ‖p.leadingCoeff‖ * ‖(p.roots.map fun z => T - z).prod‖ :=
            mul_le_mul_of_nonneg_left w728137 (norm_nonneg _)
    rw [← Real.mul_rpow (by positivity) (norm_nonneg _)]
    exact Real.rpow_le_rpow (by positivity) w137697 hα
  have w255646 : MeasureTheory.volume U ≤ ENNReal.ofReal (ρ ^ 2 * Real.pi / 4) := by
    have hc : (p.roots.toFinset.card : ℝ) ≤ N := by
      exact_mod_cast (Multiset.toFinset_card_le _).trans
        ((IsAlgClosed.card_roots_eq_natDegree (p := p)).le.trans hN)
    calc MeasureTheory.volume U
        ≤ ∑ z ∈ p.roots.toFinset, MeasureTheory.volume (Metric.ball z (δ * ρ)) :=
          MeasureTheory.measure_biUnion_finset_le _ _
      _ = ∑ z ∈ p.roots.toFinset, ENNReal.ofReal ((δ * ρ) ^ 2 * Real.pi) :=
          Finset.sum_congr rfl fun z _ => hvol z _ (by positivity)
      _ = ENNReal.ofReal (p.roots.toFinset.card * ((δ * ρ) ^ 2 * Real.pi)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (ρ ^ 2 * Real.pi / 4) := by
          apply ENNReal.ofReal_le_ofReal
          have w545705 : 0 ≤ ρ ^ 2 * Real.pi := by positivity
          calc (p.roots.toFinset.card : ℝ) * ((δ * ρ) ^ 2 * Real.pi)
              = (p.roots.toFinset.card * δ ^ 2) * (ρ ^ 2 * Real.pi) := by ring
            _ ≤ (N * δ ^ 2) * (ρ ^ 2 * Real.pi) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) w545705
            _ ≤ 1 / 4 * (ρ ^ 2 * Real.pi) := mul_le_mul_of_nonneg_right w168020 w545705
            _ = ρ ^ 2 * Real.pi / 4 := by ring
  have w970961 : ENNReal.ofReal (Real.pi * ρ ^ 2 / 2) ≤ MeasureTheory.volume S := by
    have hsub : Metric.ball c ρ ⊆ S ∪ U := by
      intro T hT
      by_cases h : T ∈ U
      · exact Or.inr h
      · exact Or.inl ⟨hT, h⟩
    have h1 : ENNReal.ofReal (ρ ^ 2 * Real.pi) ≤
        MeasureTheory.volume S + ENNReal.ofReal (ρ ^ 2 * Real.pi / 4) := by
      rw [← hvol c ρ hρ.le]
      exact (MeasureTheory.measure_mono hsub).trans
        ((MeasureTheory.measure_union_le _ _).trans (add_le_add le_rfl w255646))
    have h2 := tsub_le_iff_right.mpr h1
    rw [← ENNReal.ofReal_sub _ (by positivity)] at h2
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) h2
    nlinarith [Real.pi_pos, sq_nonneg ρ]
  calc ENNReal.ofReal (Real.pi / 2 * (k ^ N) ^ α * ‖p.eval c‖ ^ α * ρ ^ 2)
      = ENNReal.ofReal ((k ^ N) ^ α * ‖p.eval c‖ ^ α) *
          ENNReal.ofReal (Real.pi * ρ ^ 2 / 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf
    _ ≤ ENNReal.ofReal ((k ^ N) ^ α * ‖p.eval c‖ ^ α) * MeasureTheory.volume S := by gcongr
    _ = ∫⁻ _ in S, ENNReal.ofReal ((k ^ N) ^ α * ‖p.eval c‖ ^ α) :=
        (MeasureTheory.setLIntegral_const _ _).symm
    _ ≤ ∫⁻ T in S, ENNReal.ofReal (‖p.eval T‖ ^ α) :=
        MeasureTheory.setLIntegral_mono' hS fun T hT => ENNReal.ofReal_le_ofReal (w167635 T hT)
    _ ≤ ∫⁻ T in Metric.ball c ρ, ENNReal.ofReal (‖p.eval T‖ ^ α) :=
        MeasureTheory.lintegral_mono_set Set.sdiff_subset

theorem w390557 : w840472 := by
  have one : ∀ p : ℕ × ℝ, (1 : ℝ) ≤ ((2 * ((p.1 : ℝ) + 1)) ^ p.1) ^ ⌈p.2⌉₊ := fun p =>
    one_le_pow₀ (one_le_pow₀ (by linarith [(Nat.cast_nonneg p.1 : (0 : ℝ) ≤ p.1)]))
  refine ⟨fun p => v874003 (((2 * ((p.1 : ℝ) + 1)) ^ p.1) ^ ⌈p.2⌉₊)⁻¹,
    .w018938 (.w855589 _ one) (by simp only [inv_inv]; fun_prop), fun N α hα => ⟨_, by positivity, rfl, ?_⟩⟩
  intro p c ρ hN hρ
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (v296260 N α hα p c ρ hN hρ)
  have e : (1 / ((N : ℝ) + 1) / 2) ^ N = ((2 * ((N : ℝ) + 1)) ^ N)⁻¹ := by
    rw [← inv_pow]; congr 1; field_simp
  have h1 : (1 : ℝ) ≤ (2 * ((N : ℝ) + 1)) ^ N := one_le_pow₀ (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  have h2 : (((2 * ((N : ℝ) + 1)) ^ N) ^ ⌈α⌉₊)⁻¹ ≤ ((1 / ((N : ℝ) + 1) / 2) ^ N) ^ α := by
    rw [e, Real.inv_rpow (by positivity), ← Real.rpow_natCast _ ⌈α⌉₊]
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil α))
  have h3 : (1 : ℝ) ≤ Real.pi / 2 := Real.one_le_pi_div_two
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h2.trans ?_) (by positivity)) (by positivity)
  exact le_mul_of_one_le_left (by positivity) h3

end w439130.w618655.w056094
