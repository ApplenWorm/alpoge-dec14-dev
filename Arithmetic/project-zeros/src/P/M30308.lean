module

public import P.M93675

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

open scoped NNReal BigOperators
open MeasureTheory

noncomputable section

namespace w920300.v493898.w008961

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
private theorem w918955 : ∀ᵐ μ ∂(w099946 p), μ ∈ Set.Ico (1 : ℝ) p := by
  unfold w099946
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ico)

private theorem w211369 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hfB : ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, f μ ≤ B) (hgB : ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, g μ ≤ B) :
    Integrable (fun μ => (w883580.v036057 p f μ : ℝ) * (w883580.v036057 p g μ : ℝ)) (w099946 p) := by
  obtain ⟨w439279, hBf⟩ := hfB
  obtain ⟨w269095, hBg⟩ := hgB
  have w187845 : Measurable (w883580.v036057 p f) := hf.indicator w883580.Cone.w196528
  have w894435 : Measurable (w883580.v036057 p g) := hg.indicator w883580.Cone.w196528
  refine Integrable.of_bound (w187845.coe_nnreal_real.mul w894435.coe_nnreal_real).aestronglyMeasurable
    ((w439279 : ℝ) * w269095) ?_
  filter_upwards [w918955 (p := p)] with μ hμ
  have h1 : w883580.v036057 p f μ ≤ w439279 := by
    unfold w883580.v036057
    exact (Set.indicator_le_self _ _ μ).trans (hBf μ hμ)
  have h2 : w883580.v036057 p g μ ≤ w269095 := by
    unfold w883580.v036057
    exact (Set.indicator_le_self _ _ μ).trans (hBg μ hμ)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact_mod_cast mul_le_mul' h1 h2

private theorem w772897 (r : ℕ) : ∑ i : Fin (r + 1), w047857.w687699 r i = 0 := by
  have h2 : (∑ i : Fin (r + 1), ((i : ℕ) : ℝ)) * 2 = ((r : ℝ) + 1) * r := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) (r + 1)]
    have h := Finset.sum_range_id_mul_two (r + 1)
    rw [Nat.add_sub_cancel] at h
    have h' := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at h'
    linarith
  simp only [w047857.w687699, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  linarith

theorem w939028 {n r : ℕ} {a : ℝ≥0} (ha : 0 < a) {b c : ℕ → ℝ → ℝ≥0}
    (hb : w883580.w849085 n b) (hc : w883580.w849085 n c) (hb01 : ∀ j μ, b j μ = 0 ∨ b j μ = 1)
    (hbs : ∀ j μ, b j μ ≠ 0 → μ ∈ v383305 p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a) :
    3 * w183652 p n (a • w631223 r b c) ((3 * a) • w604572 r a b c) - w852782 p n ((3 * a) • w604572 r a b c) =
      w183652 p n ((3 * a) • w604572 r a b c) ((3 * a) • w604572 r a b c) := by
  set K := a • w631223 r b c with hK
  set w682902 := (3 * a) • w604572 r a b c with w138854
  obtain ⟨w367314, ⟨w808137, w287275⟩, -, -⟩ := hb
  obtain ⟨w672386, ⟨w708367, hBc⟩, -, -⟩ := hc
  set t : Fin (r + 1) → ℝ → ℝ≥0 := fun i μ => ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * w047857.w687699 r i).toNNReal with ht
  have w708427 : ∀ i j μ, K i j μ = a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * b j μ + c j μ) := fun _ _ _ => rfl
  have w328931 : ∀ i j μ, w682902 i j μ = 3 * a * (c j μ + t i μ * b j μ) := fun _ _ _ => rfl
  have tm : ∀ i, Continuous (t i) := fun i => by simp only [ht]; fun_prop
  have w144969 : ∀ i, ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, t i μ ≤ B := fun i => by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := (p : ℝ))).bddAbove_image (tm i).continuousOn
    exact ⟨B, fun μ hμ => hB ⟨μ, Set.Ico_subset_Icc_self hμ, rfl⟩⟩
  have w809602 : ∀ i j, Measurable (K i j) := fun i j => by
    have e : K i j = fun μ => a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * b j μ + c j μ) := funext (w708427 i j)
    rw [e]
    exact measurable_const.mul ((measurable_const.mul (w367314 j)).add (w672386 j))
  have w976467 : ∀ i j, ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, K i j μ ≤ B := fun i j =>
    ⟨a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * w808137 + w708367), fun μ _ => by
      rw [w708427]
      gcongr
      · exact w287275 j μ
      · exact hBc j μ⟩
  have w812943 : ∀ i j, Measurable (w682902 i j) := fun i j => by
    have e : w682902 i j = fun μ => 3 * a * (c j μ + t i μ * b j μ) := funext (w328931 i j)
    rw [e]
    exact measurable_const.mul ((w672386 j).add ((tm i).measurable.mul (w367314 j)))
  have w890149 : ∀ i j, ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, w682902 i j μ ≤ B := fun i j => by
    obtain ⟨w809348, hBt⟩ := w144969 i
    exact ⟨3 * a * (w708367 + w809348 * w808137), fun μ hμ => by
      rw [w328931]
      gcongr
      · exact hBc j μ
      · exact hBt μ hμ
      · exact w287275 j μ⟩
  have w965897 : Measurable fun μ : ℝ => μ.toNNReal := measurable_real_toNNReal
  have w812121 : ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, (fun μ : ℝ => μ.toNNReal) μ ≤ B :=
    ⟨(p : ℝ).toNNReal, fun μ hμ => Real.toNNReal_le_toNNReal hμ.2.le⟩
  have w640401 : ∀ i j, Integrable (fun μ => (w883580.v036057 p (K i j) μ : ℝ) * (w883580.v036057 p (w682902 i j) μ : ℝ)) (w099946 p) :=
    fun i j => w211369 (w809602 i j) (w812943 i j) (w976467 i j) (w890149 i j)
  have w339596 : ∀ i j, Integrable (fun μ => (w883580.v036057 p (w682902 i j) μ : ℝ) *
      (w883580.v036057 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)) (w099946 p) :=
    fun i j => w211369 (w812943 i j) w965897 (w890149 i j) w812121
  have w851179 : ∀ i j, Integrable (fun μ => (w883580.v036057 p (w682902 i j) μ : ℝ) * (w883580.v036057 p (w682902 i j) μ : ℝ)) (w099946 p) :=
    fun i j => w211369 (w812943 i j) (w812943 i j) (w890149 i j) (w890149 i j)
  have w167635 : ∀ j μ, ∑ i : Fin (r + 1), (3 * ((w883580.v036057 p (K i j) μ : ℝ) * (w883580.v036057 p (w682902 i j) μ : ℝ)) -
      2 * (w047857.w687699 r i * ((w883580.v036057 p (w682902 i j) μ : ℝ) * (w883580.v036057 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)))) =
      ∑ i : Fin (r + 1), (w883580.v036057 p (w682902 i j) μ : ℝ) * (w883580.v036057 p (w682902 i j) μ : ℝ) := by
    intro j μ
    by_cases hm : μ ∈ v383305 p
    swap
    · simp [w883580.v036057, Set.indicator_of_notMem hm]
    simp only [w883580.v036057, Set.indicator_of_mem hm]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    rcases hb01 j μ with h0 | h1
    · rw [Finset.sum_congr rfl (g := fun i => (-(6 * (a : ℝ) * (c j μ : ℝ) * ((μ.toNNReal : ℝ≥0) : ℝ))) * w047857.w687699 r i)
        (fun i _ => by
          simp only [w708427, w328931, h0, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_ofNat,
            NNReal.coe_zero]
          ring), ← Finset.mul_sum, w772897, mul_zero]
    · obtain ⟨-, w373281, w611074⟩ := hbs j μ (by rw [h1]; exact one_ne_zero)
      have ha' : (0 : ℝ) < a := NNReal.coe_pos.2 ha
      have hμ0 : 0 ≤ μ := ha'.le.trans w373281
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.1 i.2
      have hic : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast hi
      have w802658 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
      have w653026 : -((r : ℝ) / 2) ≤ w047857.w687699 r i := by simp only [w047857.w687699]; linarith
      have w532320 : 0 ≤ 1 - 2 * μ / (3 * a) := by
        rw [sub_nonneg, div_le_one (by positivity)]
        linarith
      have w578897 : 1 - 2 * μ / (3 * a) ≤ 1 := by
        have : 0 ≤ 2 * μ / (3 * a) := by positivity
        linarith
      have hnn : 0 ≤ (r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * w047857.w687699 r i := by
        nlinarith [mul_nonneg w532320 (show 0 ≤ w047857.w687699 r i + (r : ℝ) / 2 by linarith),
          mul_nonneg (sub_nonneg.2 w578897) (show (0 : ℝ) ≤ r by positivity)]
      have hk : 3 * (a : ℝ) * (1 - 2 * μ / (3 * a)) = 3 * a - 2 * μ := by
        field_simp
      simp only [w708427, w328931, ht, h1, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_ofNat,
        NNReal.coe_one, Real.coe_toNNReal _ hnn, Real.coe_toNNReal _ hμ0, Nat.cast_sub hi]
      simp only [w047857.w687699] at hk ⊢
      linear_combination (-(3 * (a : ℝ) * ((c j μ : ℝ) + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) *
        ((r : ℝ) / 2 - ((i : ℕ) : ℝ))) * 1)) * ((r : ℝ) / 2 - ((i : ℕ) : ℝ))) * hk
  have hL : 3 * w183652 p n K w682902 - w852782 p n w682902 = ∑ j ∈ Finset.range n, ∫ μ, ∑ i : Fin (r + 1),
      (3 * ((w883580.v036057 p (K i j) μ : ℝ) * (w883580.v036057 p (w682902 i j) μ : ℝ)) -
      2 * (w047857.w687699 r i * ((w883580.v036057 p (w682902 i j) μ : ℝ) * (w883580.v036057 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)))) ∂w099946 p := by
    have e : ∀ j, ∫ μ, ∑ i : Fin (r + 1),
        (3 * ((w883580.v036057 p (K i j) μ : ℝ) * (w883580.v036057 p (w682902 i j) μ : ℝ)) -
        2 * (w047857.w687699 r i * ((w883580.v036057 p (w682902 i j) μ : ℝ) * (w883580.v036057 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)))) ∂w099946 p =
        ∑ i : Fin (r + 1), (3 * w025060 p (w883580.v036057 p (K i j)) (w883580.v036057 p (w682902 i j)) -
          2 * (w047857.w687699 r i * w025060 p (w883580.v036057 p (w682902 i j)) (w883580.v036057 p fun μ : ℝ => μ.toNNReal))) := fun j => by
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_sub ((w640401 i j).const_mul 3) (((w339596 i j).const_mul (w047857.w687699 r i)).const_mul 2),
          integral_const_mul, integral_const_mul, integral_const_mul]
        rfl
      · intro i _
        exact ((w640401 i j).const_mul 3).sub (((w339596 i j).const_mul (w047857.w687699 r i)).const_mul 2)
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_comm]
    unfold w183652 w852782 w883580.Cone.v376252
    simp only [Finset.sum_sub_distrib, Finset.mul_sum]
  have hR : w183652 p n w682902 w682902 = ∑ j ∈ Finset.range n, ∫ μ, ∑ i : Fin (r + 1),
      (w883580.v036057 p (w682902 i j) μ : ℝ) * (w883580.v036057 p (w682902 i j) μ : ℝ) ∂w099946 p := by
    have e : ∀ j, ∫ μ, ∑ i : Fin (r + 1), (w883580.v036057 p (w682902 i j) μ : ℝ) * (w883580.v036057 p (w682902 i j) μ : ℝ) ∂w099946 p =
        ∑ i : Fin (r + 1), w025060 p (w883580.v036057 p (w682902 i j)) (w883580.v036057 p (w682902 i j)) := fun j => by
      rw [integral_finsetSum]
      · rfl
      · intro i _
        exact w851179 i j
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_comm]
    rfl
  rw [hL, hR]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact integral_congr_ae (Filter.Eventually.of_forall fun μ => w167635 j μ)

end w920300.v493898.w008961
