module

public import P.M04716
public import P.M29208
public import P.M16257
public import P.M83333
public import P.M46169
public import P.M13286

@[expose] public section

namespace w920300

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

namespace w426268

open w637037

theorem v789535 (T : ℝ) (f : ℝ → ℂ) :
    (∫ u in (0 : ℝ)..T, starRingEnd ℂ (f u)) = starRingEnd ℂ (∫ u in (0 : ℝ)..T, f u) := by
  simp only [intervalIntegral, integral_conj, map_sub]

theorem w963813 (T : ℝ) (F : ℝ → ℝ) (t : ℝ) :
    w293982 T F (t * I) = w857576 T F t := by
  unfold w293982 w857576
  congr 1
  funext u
  ring_nf

theorem w097845 (T : ℝ) (F : ℝ → ℝ) (t : ℝ) :
    w293982 T F (-(t * I)) = starRingEnd ℂ (w857576 T F t) := by
  unfold w293982 w857576
  rw [← v789535]
  congr 1
  funext u
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_ofReal,
    Complex.conj_ofReal, Complex.conj_I]
  ring_nf

theorem w605997 (T : ℝ) (F : G → ℝ → ℝ) (z : ℂ) :
    ∑ σ : G, w996487 T F σ z =
      (∑ τ : G, w293982 T (F τ) z) * ∑ τ : G, w293982 T (F τ) (-z) := by
  unfold w996487
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => rfl

theorem w195506 (T : ℝ) (F : G → ℝ → ℝ) (t : ℝ) :
    ∑ σ : G, w996487 T F σ (t * I) = ((‖∑ τ : G, w857576 T (F τ) t‖ ^ 2 : ℝ) : ℂ) := by
  rw [w605997]
  simp only [w963813, w097845, ← map_sum, Complex.mul_conj']
  push_cast
  ring

theorem w466519 (D : v478720 sh) (T : ℝ) (k : D.idx) (F : G → ℝ → ℝ) (t : ℝ) :
    ∑ σ : G, D.coef σ k * w996487 T F σ (t * I) = D.v137121 T k F F t := by
  simp only [w996487, v478720.v137121, w963813, w097845]

theorem w036411 (D : v478720 sh) (T : ℝ) (k : D.idx) (F : G → ℝ → ℝ) (t : ℝ) :
    (D.v137121 T k F F t).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  simp only [v478720.v137121, map_sum, map_mul, Complex.conj_conj, ← D.w611589]
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun σ => ?_
  simp only [Equiv.inv_apply, inv_inv]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ => ?_
  simp only [Equiv.coe_mulLeft, inv_mul_cancel_left]
  ring

theorem w178739 (T : ℝ) (F : ℝ → ℝ) (r : ℝ) :
    w293982 T F r = ((∫ u in (0 : ℝ)..T, F u * Real.exp (r * u) : ℝ) : ℂ) := by
  unfold w293982
  rw [← intervalIntegral.integral_ofReal]
  congr 1
  funext u
  push_cast
  ring_nf

theorem w307227 (D : v478720 sh) {T : ℝ} (F : G → ℝ → ℝ) (δ t : ℝ) :
    (∑ σ : G, w996487 T F σ (2 - (1 / 2 + δ) + t * I) *
      (1 / ((Fintype.card G : ℂ) * (2 + t * I - 1)) -
        ∑ k, D.coef σ k * (deriv (D.fn k) (2 + t * I) / D.fn k (2 + t * I)))) =
      (∑ σ : G, w996487 T F σ (2 - (1 / 2 + δ) + t * I) / (2 - 1 + t * I)) /
          (Fintype.card G : ℂ) -
        ∑ σ : G, w996487 T F σ (2 - (1 / 2 + δ) + t * I) *
          ∑ k, D.coef σ k * logDeriv (D.fn k) (2 + t * I) := by
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [logDeriv_apply]
  rw [show (2 + (t : ℂ) * I - 1) = 2 - 1 + t * I by ring, one_div ((Fintype.card G : ℂ) * _),
    mul_inv]
  ring

end w426268

open w637037 w426268 in
theorem v478720.w809984 (D : v478720 sh) (w800729 : w883580.w909312 sh) {T δ : ℝ} (hT : 0 < T)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) {F : G → ℝ → ℝ} (hF : w553128 T F) :
    w229162 sh 0 T δ (w334233 F) =
      (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp (-((1 / 2 - δ) * u))) *
          (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp ((1 / 2 - δ) * u)) / Fintype.card G +
        1 / (2 * Real.pi) * (∫ t : ℝ, ((1 / 2 + δ + t * I - 1)⁻¹).re *
          ‖∑ τ : G, w857576 T (F τ) t‖ ^ 2 / Fintype.card G) -
        1 / (2 * Real.pi) * D.w874905 T δ F := by
  have e1 := (w935590 (δ := δ) hT hF sh).unique
    (w533436 D w800729 hT hF)
  have w937357 := fun σ => w178268 hT hF σ (b := 1 / 2 + δ) (c0 := 1 / 2 + δ) (c1 := 2)
    (by linarith) (by norm_num)
  simp only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    sub_self, zero_add] at w937357
  have hL2 : ∀ σ k, Integrable fun t : ℝ =>
      w996487 T F σ (2 - (1 / 2 + δ) + t * I) * logDeriv (D.fn k) (2 + t * I) := by
    intro σ k
    simpa using w700807 D hT hδ hδ1 hF σ k (c := 2) (by linarith) le_rfl
  have w836084 : ∀ σ k, Integrable fun t : ℝ =>
      w996487 T F σ (t * I) * logDeriv (D.fn k) (1 / 2 + δ + t * I) := by
    intro σ k
    have := w700807 D hT hδ hδ1 hF σ k (c := 1 / 2 + δ) le_rfl (by linarith)
    simp only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      sub_self, zero_add] at this
    exact this
  have w775326 : Integrable fun t : ℝ => ∑ σ : G, w996487 T F σ (2 - (1 / 2 + δ) + t * I) *
      ∑ k, D.coef σ k * logDeriv (D.fn k) (2 + t * I) := by
    refine (integrable_finset_sum Finset.univ fun σ _ =>
      integrable_finset_sum Finset.univ fun k _ => (hL2 σ k).const_mul (D.coef σ k)).congr
      (Filter.Eventually.of_forall fun t => ?_)
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  have hsplit := fun t => w307227 D (T := T) F δ t
  have e2 : (∫ t : ℝ, ∑ σ : G, w996487 T F σ (2 - (1 / 2 + δ) + t * I) *
      (1 / ((Fintype.card G : ℂ) * (2 + t * I - 1)) -
        ∑ k, D.coef σ k * (deriv (D.fn k) (2 + t * I) / D.fn k (2 + t * I)))) =
      (∑ σ : G, ∫ t : ℝ, w996487 T F σ (2 - (1 / 2 + δ) + t * I) / (2 - 1 + t * I)) /
          (Fintype.card G : ℂ) -
        ∫ t : ℝ, ∑ σ : G, w996487 T F σ (2 - (1 / 2 + δ) + t * I) *
          ∑ k, D.coef σ k * logDeriv (D.fn k) (2 + t * I) := by
    simp_rw [hsplit]
    rw [integral_sub ((integrable_finset_sum _ fun σ _ => (w937357 σ).1).div_const _) w775326,
      integral_div, integral_finset_sum _ fun σ _ => (w937357 σ).1]
  have w694113 := w243243 D hT hδ hδ1 hF
  have w033666 : 1 / (2 * (Real.pi : ℂ)) * (∑ σ : G, ∫ t : ℝ,
        w996487 T F σ (2 - (1 / 2 + δ) + t * I) / (2 - 1 + t * I)) -
      1 / (2 * (Real.pi : ℂ)) * (∑ σ : G, ∫ t : ℝ,
        w996487 T F σ (t * I) / (1 / 2 + δ - 1 + t * I)) =
      ∑ σ : G, w996487 T F σ (1 - (1 / 2 + δ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun σ _ => (w937357 σ).2.2
  have w574061 : ∑ σ : G, ∫ t : ℝ, w996487 T F σ (t * I) / (1 / 2 + δ - 1 + t * I) =
      ∫ t : ℝ, ∑ σ : G, w996487 T F σ (t * I) / (1 / 2 + δ - 1 + t * I) :=
    (integral_finset_sum _ fun σ _ => (w937357 σ).2.1).symm
  have hC : (w229162 sh 0 T δ (w334233 F) : ℂ) =
      (∑ σ : G, w996487 T F σ (1 - (1 / 2 + δ))) / (Fintype.card G : ℂ) +
        1 / (2 * (Real.pi : ℂ)) * (∫ t : ℝ,
          (∑ σ : G, w996487 T F σ (t * I) / (1 / 2 + δ - 1 + t * I)) /
            (Fintype.card G : ℂ)) -
        1 / (2 * (Real.pi : ℂ)) * ∫ t : ℝ, ∑ σ : G, w996487 T F σ (t * I) *
          ∑ k, D.coef σ k * logDeriv (D.fn k) (1 / 2 + δ + t * I) := by
    rw [integral_div, ← w574061]
    linear_combination e1 + 1 / (2 * (Real.pi : ℂ)) * e2 - 1 / (2 * (Real.pi : ℂ)) * w694113 +
      w033666 / (Fintype.card G : ℂ)
  have hres : (∑ σ : G, w996487 T F σ (1 - (1 / 2 + δ))) / (Fintype.card G : ℂ) =
      (((∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp (-((1 / 2 - δ) * u))) *
        (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp ((1 / 2 - δ) * u)) /
          Fintype.card G : ℝ) : ℂ) := by
    rw [w605997, show (1 : ℂ) - (1 / 2 + δ) = ((1 / 2 - δ : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_neg]
    simp only [w178739, neg_mul]
    push_cast
    ring
  have w388570 : Integrable fun t : ℝ =>
      (∑ σ : G, w996487 T F σ (t * I) / (1 / 2 + δ - 1 + t * I)) / (Fintype.card G : ℂ) :=
    (integrable_finset_sum _ fun σ _ => (w937357 σ).2.1).div_const _
  have hmid : (∫ t : ℝ,
      (∑ σ : G, w996487 T F σ (t * I) / (1 / 2 + δ - 1 + t * I)) /
        (Fintype.card G : ℂ)).re =
      ∫ t : ℝ, ((1 / 2 + δ + t * I - 1)⁻¹).re *
        ‖∑ τ : G, w857576 T (F τ) t‖ ^ 2 / Fintype.card G := by
    have h := integral_re w388570
    simp only [RCLike.re_to_complex] at h
    rw [← h]
    congr 1
    funext t
    rw [← Finset.sum_div, w195506,
      show (1 / 2 + (δ : ℂ) - 1 + t * I) = 1 / 2 + δ + t * I - 1 by ring,
      show ((‖∑ τ : G, w857576 T (F τ) t‖ ^ 2 : ℝ) : ℂ) / (1 / 2 + δ + t * I - 1) /
          (Fintype.card G : ℂ) =
        ((‖∑ τ : G, w857576 T (F τ) t‖ ^ 2 / Fintype.card G : ℝ) : ℂ) *
          (1 / 2 + δ + t * I - 1)⁻¹ by push_cast; ring,
      Complex.re_ofReal_mul]
    ring
  have w579418 : ∀ t : ℝ, (∑ σ : G, w996487 T F σ (t * I) *
      ∑ k, D.coef σ k * logDeriv (D.fn k) (1 / 2 + δ + t * I)) =
      ∑ k, D.v137121 T k F F t * logDeriv (D.fn k) (1 / 2 + δ + t * I) := by
    intro t
    simp only [← w466519, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun σ _ => ?_
    ring
  have hPL : ∀ k, Integrable fun t : ℝ =>
      D.v137121 T k F F t * logDeriv (D.fn k) (1 / 2 + δ + t * I) := by
    intro k
    refine (integrable_finset_sum Finset.univ fun σ _ => (w836084 σ k).const_mul (D.coef σ k)).congr
      (Filter.Eventually.of_forall fun t => ?_)
    simp only [← w466519, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    ring
  have w586210 : (∫ t : ℝ, ∑ σ : G, w996487 T F σ (t * I) *
      ∑ k, D.coef σ k * logDeriv (D.fn k) (1 / 2 + δ + t * I)).re = D.w874905 T δ F := by
    simp_rw [w579418]
    rw [integral_finset_sum _ fun k _ => hPL k, Complex.re_sum]
    unfold v478720.w874905
    refine Finset.sum_congr rfl fun k _ => ?_
    have h := integral_re (hPL k)
    simp only [RCLike.re_to_complex] at h
    rw [← h]
    congr 1
    funext t
    simp only [v478720.v668546, Complex.mul_re, w036411, zero_mul, sub_zero]
    ring
  have w795422 := congrArg Complex.re hC
  rw [hres] at w795422
  simp only [Complex.ofReal_re, Complex.add_re, Complex.sub_re] at w795422
  have hc : (1 / (2 * (Real.pi : ℂ))) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; ring
  rw [hc, Complex.re_ofReal_mul, Complex.re_ofReal_mul, w586210, hmid] at w795422
  exact w795422

end w920300
