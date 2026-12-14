import P.M47487
set_option autoImplicit false

open MeasureTheory Complex
namespace w675311.w776185
namespace w209888
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (q : V →L⋆[ℂ] V →L[ℂ] ℂ) {f g : (Fin n → ℂ) → V}
theorem v122109 (P : V →L[ℂ] V) (X : Fin n → ℂ) (a : ContDiff ℝ 1 f) (b : ContDiff ℝ 1 g) (k : HasCompactSupport f) : Integrable (fun y => q (fderiv ℝ f y X) (P (g y))) ∧
    Integrable (fun y => q (f y) (P (fderiv ℝ g y X))) ∧ ∫ y, q (f y) (P (fderiv ℝ g y X)) = -∫ y, q (fderiv ℝ f y X) (P (g y)) := by
  let B : V →L[ℝ] V →L[ℝ] ℂ := (LinearMap.mk₂ ℝ (fun u v => q u (P v)) (by simp) (fun c u v => by rw [← Complex.coe_smul, map_smulₛₗ]; simp) (by simp)
    fun c u v => by rw [← Complex.coe_smul, map_smul, map_smul]; simp).mkContinuous₂ (‖q‖ * ‖P‖) fun u v =>
      (q.le_opNorm₂ u (P v)).trans ((mul_le_mul_of_nonneg_left (P.le_opNorm v) (by positivity)).trans_eq (by ring))
  have i {u v : (Fin n → ℂ) → V} (w144888 : Continuous u) (w321856 : Continuous v) (k : HasCompactSupport u) : Integrable fun y => B (u y) (v y) :=
    ((B.continuous.comp w144888).clm_apply w321856).integrable_of_hasCompactSupport (k.mono fun y h z => h (by simp [z]))
  have w674330 := i ((a.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := X))) b.continuous (k.fderiv_apply ℝ X)
  have w399631 := i a.continuous ((b.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := X))) k
  exact ⟨w674330, w399631, integral_bilinear_fderiv_right_eq_neg_left_of_integrable w674330 w399631 (i a.continuous b.continuous k) (fun y _ => a.differentiable one_ne_zero y) fun y _ => b.differentiable one_ne_zero y⟩
theorem all {ι : Type} [Fintype ι] (P : ι → V →L[ℂ] V) (s : ∀ i u v, q (P i u) v = q u (P i v)) (X : ι → Fin n → ℂ) (a : ContDiff ℝ 1 f) (b : ContDiff ℝ 1 g) (k : HasCompactSupport f) :
    ∫ y, q (∑ i, P i (fderiv ℝ f y (X i))) (g y) = -∫ y, q (f y) (∑ i, P i (fderiv ℝ g y (X i))) := by
  simp only [map_sum, ContinuousLinearMap.sum_apply, s]
  rw [integral_finsetSum _ fun i _ => (v122109 q (P i) (X i) a b k).1, integral_finsetSum _ fun i _ => (v122109 q (P i) (X i) a b k).2.1, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => (neg_eq_iff_eq_neg.2 (v122109 q (P i) (X i) a b k).2.2).symm
theorem v044035 (A B : Fin n → V →L[ℂ] V) (s : ∀ j u v, q (A j u) v = q u (B j v)) (s' : ∀ j u v, q (B j u) v = q u (A j v)) (d : ((Fin n → ℂ) → V) → (Fin n → ℂ) → V)
    (e : ∀ f y, d f y = ∑ j, A j ((1 / 2 : ℂ) • (fderiv ℝ f y (Pi.single j 1) - I • fderiv ℝ f y (Pi.single j I))) + ∑ j, B j ((1 / 2 : ℂ) • (fderiv ℝ f y (Pi.single j 1) + I • fderiv ℝ f y (Pi.single j I))))
    (a : ContDiff ℝ 1 f) (b : ContDiff ℝ 1 g) (k : HasCompactSupport f) : ∫ y, q (d f y) (g y) = -∫ y, q (f y) (d g y) := by
  have e' (f y) : d f y = ∑ i : Fin n ⊕ Fin n, Sum.elim (fun j => (1 / 2 : ℂ) • (A j + B j)) (fun j => (1 / 2 : ℂ) • I • (B j - A j)) i
      (fderiv ℝ f y (Sum.elim (fun j => Pi.single j 1) (fun j => Pi.single j I) i)) := by
    rw [e, Fintype.sum_sum_type, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp; module
  simp only [e']
  refine all q _ ?_ _ a b k
  rintro (j | j) u v <;> simp [s, s', map_ofNat] <;> ring
end w209888
theorem w172455 : w907717 := fun _ _ _ _ _ G _ _ _ _ a b => w209888.v044035 G.q G.a G.b (fun _ => G.w745872 _) (fun j u v => (G.w745872 _ u v).trans (by
  rw [show w391106 (w391106 (w833574 j)) = w833574 j from ContinuousLinearMap.ext fun _ => Complex.conj_conj _]; rfl)) G.w544493 (fun _ _ => rfl) (a.2.1.of_le (by exact_mod_cast le_top))
    (b.2.1.of_le (by exact_mod_cast le_top)) (.intro a.1 a.2.2)
end w675311.w776185
