module

public import P.M96366
public import P.M14115

@[expose] public section

namespace w920300.w637037

open Complex MeasureTheory Filter Topology

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem w533436 (D : v478720 sh) (w800729 : w883580.w909312 sh) {T δ : ℝ} (hT : 0 < T)
    {F : G → ℝ → ℝ} (hF : w553128 T F) :
    HasSum (fun pj : ℕ × ℕ => ∑ σ : G,
        w150584 sh σ (1 / 2 + δ) pj * (w061942 T F σ (pj.2 * Real.log pj.1) : ℂ))
      (1 / (2 * Real.pi) * ∫ t : ℝ, ∑ σ : G, w996487 T F σ (2 - (1 / 2 + δ) + t * I) *
        (1 / ((Fintype.card G : ℂ) * (2 + t * I - 1)) -
          ∑ k, D.coef σ k * (deriv (D.fn k) (2 + t * I) / D.fn k (2 + t * I)))) := by
  set c : ℝ := 2 - (1 / 2 + δ) with hc
  have hz : ∀ t : ℝ, (2 : ℂ) - (1 / 2 + δ) + t * I = (c : ℂ) + t * I := fun t => by
    rw [hc]; push_cast; ring
  simp_rw [hz]
  have w759487 : ∀ (σ : G) (pj : ℕ × ℕ) (t : ℝ), w150584 sh σ (1 / 2 + δ) pj *
      cexp (-(((c : ℂ) + t * I) * ((pj.2 * Real.log pj.1 : ℝ) : ℂ))) =
        w150584 sh σ (2 + t * I) pj := by
    intro σ pj t
    unfold w150584
    split_ifs with hp
    · have hp0 : (pj.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.1.ne_zero
      rw [Complex.cpow_def_of_ne_zero hp0, Complex.cpow_def_of_ne_zero hp0, mul_assoc,
        ← Complex.exp_add]
      congr 2
      push_cast
      rw [hc]
      push_cast
      ring
    · simp
  have w903072 : ∀ σ, Integrable (fun t : ℝ => w996487 T F σ (c + t * I)) := fun σ =>
    w920300.w426935.w161352 hT hF σ c
  have hnorm : ∀ (σ : G) (pj : ℕ × ℕ) (t : ℝ), ‖w150584 sh σ (2 + t * I) pj‖ =
      ‖w150584 sh σ (2 + ((0 : ℝ) : ℂ) * I) pj‖ := by
    intro σ pj t
    have w795422 : ∀ s y : ℝ, (-(((c : ℂ) + s * I) * (y : ℂ))).re = -(c * y) := fun s y => by
      simp [Complex.mul_re]
    rw [← w759487 σ pj t, ← w759487 σ pj 0, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, w795422,
      w795422]
  obtain ⟨w, w381514⟩ : ∃ w : G → ℕ × ℕ → ℝ,
      w = fun σ pj => ‖w150584 sh σ (2 + ((0 : ℝ) : ℂ) * I) pj‖ := ⟨_, rfl⟩
  have hw : ∀ σ, Summable (w σ) := fun σ => by
    rw [w381514]
    exact summable_norm_iff.2 (D.w930249 σ _ (by norm_num)).summable
  have w955362 : ∀ (σ : G) (pj : ℕ × ℕ),
      AEStronglyMeasurable (fun t : ℝ => w150584 sh σ (2 + t * I) pj) volume := by
    intro σ pj
    have e : (fun t : ℝ => w150584 sh σ (2 + t * I) pj) = fun t : ℝ =>
        w150584 sh σ (1 / 2 + δ) pj *
          cexp (-(((c : ℂ) + t * I) * ((pj.2 * Real.log pj.1 : ℝ) : ℂ))) :=
      funext fun t => (w759487 σ pj t).symm
    rw [e]
    exact (by fun_prop : Continuous _).aestronglyMeasurable
  have w522375 : ∀ (σ : G) (pj : ℕ × ℕ), Integrable (fun t : ℝ =>
      w996487 T F σ (c + t * I) * w150584 sh σ (2 + t * I) pj) := by
    intro σ pj
    refine ((w903072 σ).norm.mul_const (w σ pj)).mono'
      ((w903072 σ).aestronglyMeasurable.mul (w955362 σ pj)) (Filter.Eventually.of_forall fun t => ?_)
    exact le_of_eq (by rw [norm_mul, hnorm, w381514])
  obtain ⟨w523590, hFn⟩ : ∃ w523590 : ℕ × ℕ → ℝ → ℂ, w523590 = fun (pj : ℕ × ℕ) (t : ℝ) =>
      ∑ σ, w996487 T F σ (c + t * I) * w150584 sh σ (2 + t * I) pj := ⟨_, rfl⟩
  have w216346 : ∀ pj, Integrable (w523590 pj) := fun pj => by
    simp only [hFn]
    exact integrable_finset_sum _ fun σ _ => w522375 σ pj
  have hbound : ∀ pj, ∫ t, ‖w523590 pj t‖ ≤
      ∑ σ, (∫ t : ℝ, ‖w996487 T F σ (c + t * I)‖) * w σ pj := by
    intro pj
    calc ∫ t, ‖w523590 pj t‖ ≤ ∫ t : ℝ, ∑ σ, ‖w996487 T F σ (c + t * I)‖ * w σ pj := by
          refine integral_mono (w216346 pj).norm
            (integrable_finset_sum _ fun σ _ => (w903072 σ).norm.mul_const _) fun t => ?_
          simp only [hFn]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => le_of_eq ?_)
          rw [norm_mul, hnorm, w381514]
      _ = ∑ σ, (∫ t : ℝ, ‖w996487 T F σ (c + t * I)‖) * w σ pj := by
          rw [integral_finset_sum _ fun σ _ => (w903072 σ).norm.mul_const _]
          exact Finset.sum_congr rfl fun σ _ => integral_mul_const _ _
  have hsum : Summable fun pj => ∫ t, ‖w523590 pj t‖ :=
    Summable.of_nonneg_of_le (fun pj => integral_nonneg fun t => norm_nonneg _) hbound
      (summable_sum fun σ _ => (hw σ).mul_left _)
  have w158879 := hasSum_integral_of_summable_integral_norm w216346 hsum
  have w939748 : ∀ t : ℝ, ∑' pj, w523590 pj t = ∑ σ, w996487 T F σ (c + t * I) *
      (1 / ((Fintype.card G : ℂ) * (2 + t * I - 1)) -
        ∑ k, D.coef σ k * (deriv (D.fn k) (2 + t * I) / D.fn k (2 + t * I))) := fun t => by
    simp only [hFn]
    exact (hasSum_sum fun σ _ => (D.w930249 σ (2 + t * I) (by norm_num)).mul_left
      (w996487 T F σ (c + t * I))).tsum_eq
  have w220495 : ∀ pj : ℕ × ℕ, ∑ σ : G, w150584 sh σ (1 / 2 + δ) pj *
      (w061942 T F σ (pj.2 * Real.log pj.1) : ℂ) = 1 / (2 * Real.pi) * ∫ t, w523590 pj t := by
    intro pj
    simp only [hFn]
    rw [integral_finset_sum _ fun σ _ => w522375 σ pj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    calc w150584 sh σ (1 / 2 + δ) pj * (w061942 T F σ (pj.2 * Real.log pj.1) : ℂ) =
          w150584 sh σ (1 / 2 + δ) pj * (1 / (2 * Real.pi) * ∫ t : ℝ,
            w996487 T F σ (c + t * I) *
              cexp (-(((c : ℂ) + t * I) * ((pj.2 * Real.log pj.1 : ℝ) : ℂ)))) := by
          rw [w231456 hT hF σ c]
      _ = 1 / (2 * Real.pi) * ∫ t : ℝ, w150584 sh σ (1 / 2 + δ) pj *
            (w996487 T F σ (c + t * I) *
              cexp (-(((c : ℂ) + t * I) * ((pj.2 * Real.log pj.1 : ℝ) : ℂ)))) := by
          rw [integral_const_mul]; ring
      _ = 1 / (2 * Real.pi) * ∫ t : ℝ,
            w996487 T F σ (c + t * I) * w150584 sh σ (2 + t * I) pj := by
          congr 1
          refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
          dsimp only
          rw [← w759487 σ pj t]
          ring
  have hfin := w158879.mul_left ((1 : ℂ) / (2 * Real.pi))
  convert hfin using 1
  · funext pj
    exact w220495 pj
  · congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => (w939748 t).symm)

end w920300.w637037
