module
public import P.M88718

@[expose] public section

noncomputable section
namespace w439130.v648205.w626428
open MvPolynomial
open scoped Polynomial

namespace w105538

theorem w397108 {f : w260135} {lam μ : ℚ} (h : v256876 f lam μ) : v859438 f lam μ ≠ 0 := by
  obtain ⟨m, hm, hw⟩ := h.2
  intro h0
  have hc : (v859438 f lam μ).coeff (m 0) = f.coeff m := by
    unfold v859438
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
    · simp
    · intro m' hm' w713276
      rw [Polynomial.coeff_monomial, ite_eq_right_iff]
      intro w918091
      refine absurd ?_ w713276
      have h1 : m' 1 = m 1 := by
        have hw' := (Finset.mem_filter.1 hm').2.trans hw.symm
        unfold wt at hw'
        rw [w918091] at hw'
        exact_mod_cast add_left_cancel hw'
      ext i
      fin_cases i
      · exact w918091
      · exact h1
    · intro hnot
      exact absurd (Finset.mem_filter.2 ⟨hm, hw⟩) hnot
  rw [h0, Polynomial.coeff_zero] at hc
  exact (MvPolynomial.mem_support_iff.1 hm) hc.symm

theorem w073166 (f : w260135) (z : ℚ × ℚ) :
    ((ev f z : ℚ) : ℝ) = aeval ![(z.1 : ℝ), (z.2 : ℝ)] f := by
  have hx : (![(z.1 : ℝ), (z.2 : ℝ)] : Fin 2 → ℝ) = algebraMap ℚ ℝ ∘ ![z.1, z.2] := by
    ext i
    fin_cases i <;> simp
  rw [hx, MvPolynomial.aeval_algebraMap_apply, eq_ratCast, ev, MvPolynomial.aeval_eq_eval₂Hom,
    Algebra.algebraMap_self]
  rfl

theorem w060476 (E : ℚ[X]) (hE : E ≠ 0) (κ A : ℝ) (hκ : 0 < κ) :
    ∃ e : ℝ, 0 < e ∧ ∀ w : ℝ, κ ≤ w → w ≤ A →
      (∀ a : ℝ, 0 < a → 0 < (E.map (algebraMap ℚ ℝ)).rootMultiplicity a → κ ≤ |w - a|) →
        e ≤ |Polynomial.aeval w E| := by
  set T : Set ℝ := ⋂ a : ℝ, ⋂ (_ : 0 < a),
    ⋂ (_ : 0 < (E.map (algebraMap ℚ ℝ)).rootMultiplicity a), {w | κ ≤ |w - a|} with hT
  have w236722 : IsClosed T :=
    isClosed_iInter fun a => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_id.sub continuous_const).abs
  have hK : IsCompact (Set.Icc κ A ∩ T) := isCompact_Icc.inter_right w236722
  have hmem : ∀ w : ℝ, κ ≤ w → w ≤ A →
      (∀ a : ℝ, 0 < a → 0 < (E.map (algebraMap ℚ ℝ)).rootMultiplicity a → κ ≤ |w - a|) →
        w ∈ Set.Icc κ A ∩ T := fun w h1 h2 h3 =>
    ⟨⟨h1, h2⟩, Set.mem_iInter.2 fun a => Set.mem_iInter.2 fun ha => Set.mem_iInter.2 fun hm =>
      h3 a ha hm⟩
  have w713276 : ∀ w ∈ Set.Icc κ A ∩ T, Polynomial.aeval w E ≠ 0 := by
    intro w hw h0
    have w432456 : (E.map (algebraMap ℚ ℝ)).IsRoot w := by
      rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
      exact h0
    have hpos : 0 < (E.map (algebraMap ℚ ℝ)).rootMultiplicity w :=
      (Polynomial.rootMultiplicity_pos (Polynomial.map_ne_zero hE)).2 w432456
    have hd := Set.mem_iInter.1 (Set.mem_iInter.1 (Set.mem_iInter.1 hw.2 w)
      (hκ.trans_le hw.1.1)) hpos
    simp only [sub_self, abs_zero, Set.mem_ofPred_eq] at hd
    linarith
  rcases (Set.Icc κ A ∩ T).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun w h1 h2 h3 => ?_⟩
    have := hmem w h1 h2 h3
    rw [h] at this
    exact absurd this (Set.notMem_empty w)
  · have hcont : Continuous fun w : ℝ => |Polynomial.aeval w E| :=
      (Polynomial.continuous_aeval E).abs
    obtain ⟨w₀, hw₀, w159613⟩ := hK.exists_isMinOn h hcont.continuousOn
    refine ⟨|Polynomial.aeval w₀ E|, abs_pos.2 (w713276 w₀ hw₀), fun w h1 h2 h3 => ?_⟩
    exact isMinOn_iff.1 w159613 w (hmem w h1 h2 h3)

theorem w795537 {lam μ A u v : ℝ} {i j : ℕ} (hw : i * lam + j ≤ μ) (w573381 : 1 ≤ v) (hu0 : 0 ≤ u)
    (hu : u ≤ A * v ^ lam) : u ^ i * v ^ j ≤ max 1 A ^ i * v ^ μ := by
  have w961853 : 0 < v := one_pos.trans_le w573381
  have w013595 : 0 ≤ v ^ lam := Real.rpow_nonneg w961853.le _
  have hu' : u ≤ max 1 A * v ^ lam := hu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) w013595)
  have hM : 0 ≤ max 1 A ^ i := pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  calc u ^ i * v ^ j ≤ (max 1 A * v ^ lam) ^ i * v ^ j :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu0 hu' i) (pow_nonneg w961853.le _)
    _ = max 1 A ^ i * v ^ (lam * i + j) := by
        rw [mul_pow, ← Real.rpow_mul_natCast w961853.le, Real.rpow_add w961853, Real.rpow_natCast]
        ring
    _ ≤ max 1 A ^ i * v ^ μ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le w573381 (by linarith)) hM

end w105538

open w105538 in
theorem w474006 : w073058 := by
  intro w018976 f lam μ κ A htop w605702 hκ
  obtain ⟨e, he, hE⟩ := w060476 (v859438 f lam μ) (w397108 htop) κ A hκ
  obtain ⟨c, hc1, hc⟩ := w018976 f lam μ A (e / 2) htop.1 (by positivity)
  set M : ℝ := max 1 A ^ f.degreeOf 0 with hM
  have hM1 : 1 ≤ M := one_le_pow₀ (le_max_left _ _)
  obtain ⟨q, w190203, hq⟩ := exists_rat_btwn (show (0 : ℝ) < e / (2 * M) by positivity)
  refine ⟨c, by linarith, q, by exact_mod_cast w190203, ?_⟩
  intro z hz m hm
  suffices h : (q : ℝ) * (|(z.1 : ℝ)| ^ m 0 * |(z.2 : ℝ)| ^ m 1) ≤ |((ev f z : ℚ) : ℝ)| by
    exact_mod_cast h
  obtain ⟨⟨hu0, w598513, w144612⟩, hnot⟩ := hz
  set U : ℝ := (z.1 : ℝ) with hU
  set V : ℝ := (z.2 : ℝ) with hV
  have w416294 : 0 < U := by rw [hU]; exact_mod_cast hu0
  have hV1 : 1 ≤ V := by linarith
  have hV0 : 0 < V := by linarith
  have hVl : 0 < V ^ (lam : ℝ) := Real.rpow_pos_of_pos hV0 _
  have w304116 : 0 < V ^ (μ : ℝ) := Real.rpow_pos_of_pos hV0 _
  have w752179 : κ * V ^ (lam : ℝ) < U := by
    by_contra h
    exact hnot (Or.inl ⟨hu0, not_lt.1 h, w144612⟩)
  have w226034 : ∀ a : ℝ, 0 < a → 0 < v490912 f lam μ a →
      κ * V ^ (lam : ℝ) < |U - a * V ^ (lam : ℝ)| := by
    intro a ha w960052
    by_contra h
    exact hnot (Or.inr ⟨a, ha, w960052, not_lt.1 h, w144612⟩)
  set w : ℝ := U / V ^ (lam : ℝ) with hw
  have hw1 : κ ≤ w := (le_div_iff₀ hVl).2 w752179.le
  have w503105 : w ≤ A := (div_le_iff₀ hVl).2 w598513
  have w466624 : ∀ a : ℝ, 0 < a →
      0 < ((v859438 f lam μ).map (algebraMap ℚ ℝ)).rootMultiplicity a → κ ≤ |w - a| := by
    intro a ha w960052
    have heq : w - a = (U - a * V ^ (lam : ℝ)) / V ^ (lam : ℝ) := by
      rw [hw]
      field_simp
    rw [heq, abs_div, abs_of_pos hVl, le_div_iff₀ hVl]
    exact (w226034 a ha w960052).le
  have w950536 := hE w hw1 w503105 w466624
  have happ := hc U V (by rw [abs_of_pos w416294]; exact w598513) w144612
  have w800715 : e / 2 * V ^ (μ : ℝ) ≤ |aeval ![U, V] f| := by
    have h1 : V ^ (μ : ℝ) * e ≤ |V ^ (μ : ℝ) * Polynomial.aeval w (v859438 f lam μ)| := by
      rw [abs_mul, abs_of_pos w304116]
      exact mul_le_mul_of_nonneg_left w950536 w304116.le
    have h2 := abs_sub_abs_le_abs_sub (V ^ (μ : ℝ) * Polynomial.aeval w (v859438 f lam μ))
      (aeval ![U, V] f)
    rw [abs_sub_comm] at h2
    linarith
  have hwt : (m 0 : ℝ) * lam + m 1 ≤ μ := by
    have h := (Rat.cast_le (K := ℝ)).2 (htop.1 m hm)
    push_cast [wt] at h
    exact h
  have w295639 : U ^ m 0 * V ^ m 1 ≤ M * V ^ (μ : ℝ) :=
    (w795537 hwt hV1 w416294.le w598513).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (le_max_left _ _) (monomial_le_degreeOf 0 hm)) w304116.le)
  have hq' : (q : ℝ) * M ≤ e / 2 := by
    have := mul_le_mul_of_nonneg_right hq.le (zero_le_one.trans hM1)
    rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ (by positivity : M ≠ 0)] at this
  rw [w073166, abs_of_pos w416294, abs_of_pos hV0]
  calc (q : ℝ) * (U ^ m 0 * V ^ m 1) ≤ q * (M * V ^ (μ : ℝ)) :=
        mul_le_mul_of_nonneg_left w295639 (by exact_mod_cast w190203.le)
    _ = (q * M) * V ^ (μ : ℝ) := by ring
    _ ≤ e / 2 * V ^ (μ : ℝ) := mul_le_mul_of_nonneg_right hq' w304116.le
    _ ≤ |aeval ![U, V] f| := w800715

end w439130.v648205.w626428
