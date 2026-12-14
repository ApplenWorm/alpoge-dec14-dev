import P.M43332

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

namespace w703055

private theorem w759529 {r : ℕ} (f : Fin r → ℂ → ℂ) (z s : ℂ) :
    ‖∑ i, f i z * (starRingEnd ℂ) (f i s)‖ ^ 2 ≤ v728589 f s * v728589 f z := by
  rw [mul_comm]
  refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖f i z‖) fun i => ‖f i s‖)
  gcongr
  simpa using norm_sum_le Finset.univ fun i => f i z * (starRingEnd ℂ) (f i s)

private theorem w390371 {r : ℕ} (f : Fin r → ℂ → ℂ) (s : ℂ) :
    ‖∑ i, f i s * (starRingEnd ℂ) (f i s)‖ = v728589 f s := by
  have h : ∑ i, f i s * (starRingEnd ℂ) (f i s) = (v728589 f s : ℝ) := by
    simp [v728589, w142498, Complex.mul_conj']
  rw [h, Complex.norm_real]
  exact Real.norm_of_nonneg (w584610 _)

theorem w879407 {r k : ℕ} {f : Fin r → ℂ → ℂ} {g : ℂ → ℂ} {v : ℂ → ℝ} {s : ℂ}
    (hf : ∀ i, AnalyticAt ℂ (f i) s) (hg : AnalyticAt ℂ g s) (w573381 : ∀ᶠ z in 𝓝 s, v z = v728589 f z ^ k * ‖g z‖ ^ 2)
    (hpos : 0 < v s) (hmax : IsLocalMax v s) : ∀ᶠ z in 𝓝 s, v z = v s := by
  set G : ℂ → ℂ := fun z => (∑ i, f i z * (starRingEnd ℂ) (f i s)) ^ k * g z with hG
  have hs := w573381.self_of_nhds
  have hA : 0 < v728589 f s ^ k := pos_of_mul_pos_left (hs ▸ hpos) (sq_nonneg _)
  have hle : ∀ᶠ z in 𝓝 s, ‖G z‖ ^ 2 ≤ v728589 f s ^ k * v z := by
    filter_upwards [w573381] with z hz
    rw [hz, hG, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm k, pow_mul, ← mul_assoc, ← mul_pow]
    gcongr
    exact w759529 f z s
  have heq : ‖G s‖ ^ 2 = v728589 f s ^ k * v s := by
    rw [hs, hG, norm_mul, norm_pow, w390371]
    ring
  have w292498 : AnalyticAt ℂ G s :=
    ((Finset.analyticAt_fun_sum _ fun i _ => (hf i).mul analyticAt_const).pow k).mul hg
  have w723505 : IsLocalMax (norm ∘ G) s := by
    filter_upwards [hle, hmax] with z h1 h2
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    exact h1.trans (heq ▸ mul_le_mul_of_nonneg_left h2 hA.le)
  filter_upwards [Complex.norm_eventually_eq_of_isLocalMax
    (w292498.eventually_analyticAt.mono fun z hz => hz.differentiableAt) w723505, hle, hmax] with z h1 h2 h3
  rw [h1, heq] at h2
  exact le_antisymm h3 (le_of_mul_le_mul_left h2 hA)

end w703055

end w439130.w705092.v776857
