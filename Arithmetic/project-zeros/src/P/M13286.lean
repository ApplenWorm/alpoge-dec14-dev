module

public import P.M42665
public import P.M17752

@[expose] public section

namespace w920300.w637037

open Complex MeasureTheory Filter Topology

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem w243243 (D : v478720 sh) {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    {F : G → ℝ → ℝ} (hF : w553128 T F) :
    ∫ t : ℝ, ∑ σ : G, w996487 T F σ (2 - (1 / 2 + δ) + t * I) *
        ∑ k, D.coef σ k * logDeriv (D.fn k) (2 + t * I) =
      ∫ t : ℝ, ∑ σ : G, w996487 T F σ (t * I) *
        ∑ k, D.coef σ k * logDeriv (D.fn k) (1 / 2 + δ + t * I) := by
  classical
  obtain ⟨f, hfd⟩ : ∃ f : ℂ → ℂ, ∀ s, f s = ∑ σ : G, w996487 T F σ (s - (1 / 2 + δ)) *
      ∑ k, D.coef σ k * logDeriv (D.fn k) s := ⟨_, fun _ => rfl⟩
  have hδ2 : 1 / 2 + δ ≤ 2 := by linarith
  have w546845 : ∀ τ, Differentiable ℂ (w293982 T (F τ)) := by
    intro τ
    refine w935433 hT.le (hF τ).1
      (M := |F τ 0| + (eVariationOn (F τ) (Set.Icc 0 T)).toReal) fun u hu => ?_
    have h := (hF τ).2.1.dist_le hu (⟨le_rfl, hT.le⟩ : (0 : ℝ) ∈ Set.Icc 0 T)
    rw [Real.dist_eq] at h
    have := abs_sub_abs_le_abs_sub (F τ u) (F τ 0)
    linarith
  have hpd : ∀ σ, Differentiable ℂ (w996487 T F σ) := by
    intro σ
    unfold w996487
    have := w546845
    fun_prop
  have hf : ∀ z : ℂ, 1 / 2 + δ ≤ z.re → z.re ≤ 2 → DifferentiableAt ℂ f z := by
    intro z w333658 _
    have w760782 : ∀ k, DifferentiableAt ℂ (logDeriv (D.fn k)) z := by
      intro k
      have w713276 : D.fn k z ≠ 0 := D.w566979 k z (by linarith)
      exact (((D.w112260 k).analyticAt z).deriv.differentiableAt).div ((D.w112260 k) z) w713276
    rw [show f = fun s => ∑ σ : G, w996487 T F σ (s - (1 / 2 + δ)) *
      ∑ k, D.coef σ k * logDeriv (D.fn k) s from funext hfd]
    fun_prop
  have hint : ∀ c : ℝ, 1 / 2 + δ ≤ c → c ≤ 2 → Integrable fun t : ℝ => f (c + t * I) := by
    intro c hc0 hc1
    have e : (fun t : ℝ => f (c + t * I)) = fun t : ℝ => ∑ σ : G, ∑ k, D.coef σ k *
        (w996487 T F σ (c - (1 / 2 + δ) + t * I) * logDeriv (D.fn k) (c + t * I)) := by
      funext t
      rw [hfd]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have e2 : ((c : ℂ) + (t : ℂ) * I - (1 / 2 + (δ : ℂ))) = c - (1 / 2 + δ) + t * I := by ring
      rw [e2]
      ring
    rw [e]
    exact integrable_finsetSum _ fun σ _ => integrable_finsetSum _ fun k _ =>
      (w700807 D hT hδ hδ1 hF σ k hc0 hc1).const_mul _
  choose C hC using fun τ => w633114 hT (hF τ).1 (hF τ).2.1 (-2) 2
  obtain ⟨w473844, -, w686387⟩ := D.w157998
  set w145145 : ℝ := ∑ τ : G, |C τ| with w906346
  have w557209 : 0 ≤ w145145 := Finset.sum_nonneg fun τ _ => abs_nonneg _
  have w863140 : ∀ τ, C τ ≤ w145145 := fun τ =>
    (le_abs_self _).trans (Finset.single_le_sum (fun τ _ => abs_nonneg (C τ)) (Finset.mem_univ τ))
  set A : ℝ := (Fintype.card G : ℝ) * w145145 ^ 2 with hA
  set B : ℝ := |w473844| / δ with hB
  set w189078 : ℝ := ∑ σ : G, ∑ k, ‖D.coef σ k‖ with w190810
  set K : ℝ := A * B * w189078 with hK
  have w700477 : ∀ x y : ℝ, 1 / 2 + δ ≤ x → x ≤ 2 → ‖f (x + y * I)‖ ≤ K / (|y| + 1) := by
    intro x y hx0 hx1
    have hu0 : 0 < |y| + 1 := by positivity
    have w364312 : ∀ τ, ‖w293982 T (F τ) ((x : ℂ) + y * I - (1 / 2 + δ))‖ ≤ w145145 / (|y| + 1) := by
      intro τ
      have e : ((x : ℂ) + y * I - (1 / 2 + δ)) = ((x - (1 / 2 + δ) : ℝ) : ℂ) + y * I := by
        push_cast; ring
      rw [e]
      refine (hC τ _ y (by linarith) (by linarith)).trans ?_
      rw [add_comm 1 |y|]
      exact div_le_div_of_nonneg_right (w863140 τ) hu0.le
    have w836084 : ∀ τ, ‖w293982 T (F τ) (-((x : ℂ) + y * I - (1 / 2 + δ)))‖ ≤ w145145 / (|y| + 1) := by
      intro τ
      have e : -((x : ℂ) + y * I - (1 / 2 + δ)) = ((-(x - (1 / 2 + δ)) : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [e]
      refine (hC τ _ (-y) (by linarith) (by linarith)).trans ?_
      rw [abs_neg, add_comm 1 |y|]
      exact div_le_div_of_nonneg_right (w863140 τ) hu0.le
    have w286148 : ∀ σ, ‖w996487 T F σ ((x : ℂ) + y * I - (1 / 2 + δ))‖ ≤ A / (|y| + 1) ^ 2 := by
      intro σ
      unfold w996487
      refine (norm_sum_le _ _).trans ?_
      calc ∑ τ : G, ‖w293982 T (F (σ * τ)) ((x : ℂ) + y * I - (1 / 2 + δ)) *
              w293982 T (F τ) (-((x : ℂ) + y * I - (1 / 2 + δ)))‖
          ≤ ∑ τ : G, w145145 / (|y| + 1) * (w145145 / (|y| + 1)) := by
            refine Finset.sum_le_sum fun τ _ => ?_
            rw [norm_mul]
            exact mul_le_mul (w364312 _) (w836084 _) (norm_nonneg _) (by positivity)
        _ = A / (|y| + 1) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hA]
            field_simp
    have w795422 : ((x : ℂ) + y * I).re = x := by simp
    have w588651 : ((x : ℂ) + y * I).im = y := by simp
    have w823810 : 0 ≤ Real.log (2 + |y|) := Real.log_nonneg (by linarith [abs_nonneg y])
    have w502370 : Real.log (2 + |y|) ≤ |y| + 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 + |y| by positivity)
      linarith
    have w760782 : ∀ k, ‖logDeriv (D.fn k) ((x : ℂ) + y * I)‖ ≤ B * (|y| + 1) := by
      intro k
      have h := w686387 k δ ((x : ℂ) + y * I) hδ (by linarith) (by rw [w795422]; exact hx0)
        (by rw [w795422]; linarith)
      rw [w588651] at h
      refine h.trans ?_
      rw [hB, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hδ.le
      exact (mul_le_mul_of_nonneg_right (le_abs_self w473844) w823810).trans
        (mul_le_mul_of_nonneg_left w502370 (abs_nonneg w473844))
    have hB0 : 0 ≤ B := by positivity
    rw [hfd]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ σ : G, ‖w996487 T F σ ((x : ℂ) + y * I - (1 / 2 + δ)) *
            ∑ k, D.coef σ k * logDeriv (D.fn k) ((x : ℂ) + y * I)‖
        ≤ ∑ σ : G, A / (|y| + 1) ^ 2 * ((∑ k, ‖D.coef σ k‖) * (B * (|y| + 1))) := by
          refine Finset.sum_le_sum fun σ _ => ?_
          rw [norm_mul]
          refine mul_le_mul (w286148 σ) ?_ (norm_nonneg _) (by positivity)
          refine (norm_sum_le _ _).trans ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (w760782 k) (norm_nonneg _)
      _ = K / (|y| + 1) := by
          rw [hK, w190810, Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun σ _ => ?_
          field_simp
  have hε : Tendsto (fun y : ℝ => K / (y + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
  have key := w604855 (f := f) hδ2 hf (hint _ le_rfl hδ2) (hint 2 hδ2 le_rfl) hε w700477
  have eL : ∀ t : ℝ, f ((2 : ℝ) + t * I) = ∑ σ : G, w996487 T F σ (2 - (1 / 2 + δ) + t * I) *
      ∑ k, D.coef σ k * logDeriv (D.fn k) (2 + t * I) := by
    intro t
    rw [hfd]
    push_cast
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 2
    ring
  have w316332 : ∀ t : ℝ, f ((1 / 2 + δ : ℝ) + t * I) = ∑ σ : G, w996487 T F σ (t * I) *
      ∑ k, D.coef σ k * logDeriv (D.fn k) (1 / 2 + δ + t * I) := by
    intro t
    rw [hfd]
    push_cast
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 2
    ring
  calc _ = ∫ t : ℝ, f ((2 : ℝ) + t * I) :=
        integral_congr_ae (Filter.Eventually.of_forall fun t => (eL t).symm)
    _ = ∫ t : ℝ, f ((1 / 2 + δ : ℝ) + t * I) := key.symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun t => w316332 t)

end w920300.w637037
