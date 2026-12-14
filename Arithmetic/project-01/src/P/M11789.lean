module
public import P.M94780
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Instances.Matrix

public section

noncomputable section

namespace w439130.w611278

open Matrix Complex MvPolynomial Filter Topology

private lemma w885829 {g : ℕ} {S : Matrix (Fin g) (Fin g) ℝ} (hS : S.PosDef) :
    ∃ μ > 0, ∀ v : Fin g → ℝ, μ * ∑ i, v i ^ 2 ≤ v ⬝ᵥ S *ᵥ v := by
  have hq : Continuous fun v : Fin g → ℝ => v ⬝ᵥ S *ᵥ v :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  have hsq : ∀ v : Fin g → ℝ, ∑ i, v i ^ 2 ≤ (g + 1) * ‖v‖ ^ 2 := by
    intro v
    calc ∑ i, v i ^ 2 ≤ ∑ _i : Fin g, ‖v‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h := norm_le_pi_norm v i
          rw [Real.norm_eq_abs] at h
          calc v i ^ 2 = |v i| ^ 2 := (sq_abs _).symm
            _ ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = g * ‖v‖ ^ 2 := by simp
      _ ≤ (g + 1) * ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖]
  have w269974 : ∀ v : Fin g → ℝ, v ≠ 0 → ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
    intro v w573381
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 w573381)]
  by_cases hK : (Metric.sphere (0 : Fin g → ℝ) 1).Nonempty
  · obtain ⟨w, hwK, w159613⟩ := (isCompact_sphere (0 : Fin g → ℝ) 1).exists_isMinOn hK
      hq.continuousOn
    have hw : w ≠ 0 := by
      rintro rfl
      simp at hwK
    have hm : 0 < w ⬝ᵥ S *ᵥ w := by simpa using hS.dotProduct_mulVec_pos hw
    refine ⟨(w ⬝ᵥ S *ᵥ w) / (g + 1), by positivity, fun v => ?_⟩
    by_cases w573381 : v = 0
    · subst w573381
      simp
    have h1 : w ⬝ᵥ S *ᵥ w ≤ (‖v‖⁻¹ • v) ⬝ᵥ S *ᵥ (‖v‖⁻¹ • v) :=
      isMinOn_iff.1 w159613 _ (w269974 v w573381)
    have h2 : (‖v‖⁻¹ • v) ⬝ᵥ S *ᵥ (‖v‖⁻¹ • v) = ‖v‖⁻¹ ^ 2 * (v ⬝ᵥ S *ᵥ v) := by
      simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    have hn : 0 < ‖v‖ := norm_pos_iff.2 w573381
    rw [h2] at h1
    have h3 : (w ⬝ᵥ S *ᵥ w) * ‖v‖ ^ 2 ≤ v ⬝ᵥ S *ᵥ v := by
      have h4 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖v‖)
      have h5 : ‖v‖⁻¹ ^ 2 * (v ⬝ᵥ S *ᵥ v) * ‖v‖ ^ 2 = v ⬝ᵥ S *ᵥ v := by
        field_simp
      linarith
    calc (w ⬝ᵥ S *ᵥ w) / (g + 1) * ∑ i, v i ^ 2
        ≤ (w ⬝ᵥ S *ᵥ w) / (g + 1) * ((g + 1) * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hsq v) (by positivity)
      _ = (w ⬝ᵥ S *ᵥ w) * ‖v‖ ^ 2 := by field_simp
      _ ≤ _ := h3
  · refine ⟨1, one_pos, fun v => ?_⟩
    by_cases w573381 : v = 0
    · subst w573381
      simp
    exact absurd ⟨_, w269974 v w573381⟩ hK

private lemma w486960 : ∀ {g : ℕ} (h : Fin g → ℤ → ℝ), (∀ j k, 0 ≤ h j k) →
    (∀ j, Summable (h j)) → Summable fun n : Fin g → ℤ => ∏ j, h j (n j)
  | 0, _, _, _ => Summable.of_finite
  | g + 1, h, h0, hs => by
    rw [← (Fin.consEquiv fun _ : Fin (g + 1) => ℤ).summable_iff]
    have := (hs 0).mul_of_nonneg (w486960 (fun j => h j.succ) (fun j k => h0 _ _)
      fun j => hs _) (fun k => h0 0 k) fun m => Finset.prod_nonneg fun j _ => h0 _ _
    refine this.congr fun p => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ]

private lemma w612272 {T : ℝ} (hT : 0 < T) (d : ℕ) :
    Summable fun k : ℤ => (|(k : ℝ)| + 1) ^ d * Real.exp (-Real.pi * (T * (k : ℝ) ^ 2)) := by
  have hs (m : ℕ) :
      Summable fun k : ℤ => |(k : ℝ)| ^ m * Real.exp (-Real.pi * (T * (k : ℝ) ^ 2)) := by
    simpa using summable_pow_mul_jacobiTheta₂_term_bound 0 hT m
  refine (summable_sum fun m (_ : m ∈ Finset.range (d + 1)) =>
    (hs m).mul_right (d.choose m : ℝ)).congr fun k => ?_
  rw [add_pow, Finset.sum_mul]
  exact Finset.sum_congr rfl fun m _ => by ring

private def w875331 {g M : ℕ} (c : w935068 g M) (n : Fin g → ℤ) : Fin g → ℝ :=
  fun j => (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M

private lemma w986356 {g M : ℕ} (c : w935068 g M) (n : Fin g → ℤ) :
    w659792 c n = fun j => ((w875331 c n j : ℝ) : ℂ) := by
  funext j
  simp [w659792, w875331]

private def w751500 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (v : Fin g → ℝ) : ℝ :=
  ∑ i, ∑ j, v i * (τ i j).im * v j

private lemma w231541 {g M : ℕ} (P : MvPolynomial (Fin g) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (c : w935068 g M) (n : Fin g → ℤ) :
    ‖w302433 M P τ c n‖ = ‖eval (w659792 c n) P‖ *
      Real.exp (-Real.pi * w751500 τ (w875331 c n)) := by
  rw [w302433, norm_mul, Complex.norm_exp]
  congr 2
  have hw : (fun j => ((c.2 j : ℕ) : ℂ) / M) =
      fun j => (((((c.2 j : ℕ) : ℝ) / M : ℝ)) : ℂ) := by
    funext j
    push_cast
    rfl
  rw [hw, w986356]
  simp [dotProduct, mulVec, w751500, Complex.re_sum, Finset.mul_sum,
    Complex.mul_re, Complex.mul_im]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem w327633 : w414686 := by
  intro g M P τ₀ w242663
  obtain ⟨μ, hμ, w122074⟩ := w885829 (S := (τ₀ + τ₀ᵀ).map Complex.im) w242663
  have hS : ∀ v : Fin g → ℝ, v ⬝ᵥ ((τ₀ + τ₀ᵀ).map Complex.im) *ᵥ v = 2 * w751500 τ₀ v := by
    intro v
    have h1 : v ⬝ᵥ ((τ₀ + τ₀ᵀ).map Complex.im) *ᵥ v =
        w751500 τ₀ v + ∑ i, ∑ j, v i * (τ₀ j i).im * v j := by
      simp only [w751500, dotProduct, mulVec, Matrix.map_apply, Matrix.add_apply,
        Matrix.transpose_apply, Complex.add_im, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∑ i, ∑ j, v i * (τ₀ j i).im * v j = w751500 τ₀ v := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    linarith
  set δ : ℝ := μ / 4 / (g + 1) with w930953
  have hδ : 0 < δ := by positivity
  have w578125 : δ * g ≤ μ / 4 := by
    have : δ * g = μ / 4 * (g / (g + 1)) := by
      rw [w930953]
      ring
    rw [this]
    exact mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
  refine ⟨{τ | ∀ i j, |(τ i j).im - (τ₀ i j).im| < δ}, ?_,
    fun n => (∑ m ∈ P.support, ‖P.coeff m‖) * ∏ j, ((|(n j : ℝ)| + 1) ^ degreeOf j P *
      (Real.exp (Real.pi * μ / 4) * Real.exp (-Real.pi * (μ / 8 * (n j : ℝ) ^ 2)))), ?_, ?_⟩
  · refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    have hc : Continuous fun τ : Matrix (Fin g) (Fin g) ℂ => (τ i j).im :=
      Complex.continuous_im.comp (continuous_id.matrix_elem i j)
    have := Metric.tendsto_nhds.1 (hc.tendsto τ₀) δ hδ
    simpa [Real.dist_eq] using this
  · refine Summable.mul_left _ (w486960
      (fun j (k : ℤ) => (|(k : ℝ)| + 1) ^ degreeOf j P *
      (Real.exp (Real.pi * μ / 4) * Real.exp (-Real.pi * (μ / 8 * (k : ℝ) ^ 2))))
      (fun j k => by positivity) fun j => ?_)
    refine ((w612272 (T := μ / 8) (by positivity) (degreeOf j P)).mul_left
      (Real.exp (Real.pi * μ / 4))).congr fun k => ?_
    ring
  intro τ hτ c n
  set v := w875331 c n
  have ht : ∀ j, 0 ≤ ((c.1 j : ℕ) : ℝ) / M ∧ ((c.1 j : ℕ) : ℝ) / M ≤ 1 := fun j =>
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast (c.1 j).isLt.le) (by positivity)⟩
  have habs : ∀ j, |v j| ≤ |(n j : ℝ)| + 1 := by
    intro j
    obtain ⟨h0, h1⟩ := ht j
    calc |v j| ≤ |(n j : ℝ)| + |((c.1 j : ℕ) : ℝ) / M| := abs_add_le _ _
      _ ≤ |(n j : ℝ)| + 1 := by rw [abs_of_nonneg h0]; linarith
  have w037031 : ∀ j, (n j : ℝ) ^ 2 / 2 - 1 ≤ v j ^ 2 := by
    intro j
    obtain ⟨h0, h1⟩ := ht j
    have w573381 : v j = (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M := rfl
    rw [w573381]
    nlinarith [sq_nonneg ((n j : ℝ) + 2 * (((c.1 j : ℕ) : ℝ) / M)), mul_le_mul h1 h1 h0 zero_le_one]
  have w724196 : ‖eval (w659792 c n) P‖ ≤
      (∑ m ∈ P.support, ‖P.coeff m‖) * ∏ j, (|(n j : ℝ)| + 1) ^ degreeOf j P := by
    rw [eval_eq', Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    rw [norm_mul, norm_prod]
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun j _ => norm_nonneg _)
      fun j _ => ?_) (norm_nonneg _)
    rw [norm_pow]
    have hnorm : ‖w659792 c n j‖ ≤ |(n j : ℝ)| + 1 := by
      rw [w986356, Complex.norm_real, Real.norm_eq_abs]
      exact habs j
    calc ‖w659792 c n j‖ ^ m j ≤ (|(n j : ℝ)| + 1) ^ m j :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm _
      _ ≤ _ := pow_le_pow_right₀ (by linarith [abs_nonneg (n j : ℝ)])
          (monomial_le_degreeOf j hm)
  have w540136 : μ / 4 * ∑ j, v j ^ 2 ≤ w751500 τ v := by
    have h0 : μ * ∑ j, v j ^ 2 ≤ 2 * w751500 τ₀ v := (w122074 v).trans (hS v).le
    have hsplit : w751500 τ v = w751500 τ₀ v +
        ∑ i, ∑ j, v i * ((τ i j).im - (τ₀ i j).im) * v j := by
      simp only [w751500, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have w220495 : ∀ i j, -(δ * (|v i| * |v j|)) ≤ v i * ((τ i j).im - (τ₀ i j).im) * v j := by
      intro i j
      have h1 := (hτ i j).le
      have h2 : |v i * ((τ i j).im - (τ₀ i j).im) * v j| ≤ δ * (|v i| * |v j|) := by
        rw [abs_mul, abs_mul]
        calc |v i| * |(τ i j).im - (τ₀ i j).im| * |v j| ≤ |v i| * δ * |v j| := by gcongr
          _ = δ * (|v i| * |v j|) := by ring
      exact (neg_le_neg h2).trans (neg_abs_le _)
    have hsum : -(δ * (∑ j, |v j|) ^ 2) ≤ ∑ i, ∑ j, v i * ((τ i j).im - (τ₀ i j).im) * v j := by
      have : δ * (∑ j, |v j|) ^ 2 = ∑ i, ∑ j, δ * (|v i| * |v j|) := by
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        simp_rw [Finset.mul_sum]
      rw [this, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun j _ => w220495 i j
    have hcs : (∑ j, |v j|) ^ 2 ≤ g * ∑ j, v j ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => |v j|)
      simpa [sq_abs] using this
    have hs0 : 0 ≤ ∑ j, v j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have key : δ * (∑ j, |v j|) ^ 2 ≤ μ / 4 * ∑ j, v j ^ 2 :=
      calc δ * (∑ j, |v j|) ^ 2 ≤ δ * (g * ∑ j, v j ^ 2) := mul_le_mul_of_nonneg_left hcs hδ.le
        _ = δ * g * ∑ j, v j ^ 2 := by ring
        _ ≤ μ / 4 * ∑ j, v j ^ 2 := mul_le_mul_of_nonneg_right w578125 hs0
    linarith
  have w354342 : Real.exp (-Real.pi * w751500 τ v) ≤
      ∏ j, (Real.exp (Real.pi * μ / 4) * Real.exp (-Real.pi * (μ / 8 * (n j : ℝ) ^ 2))) := by
    simp_rw [← Real.exp_add, ← Real.exp_sum]
    apply Real.exp_le_exp.2
    have w800715 : ∑ j, ((n j : ℝ) ^ 2 / 2 - 1) ≤ ∑ j, v j ^ 2 :=
      Finset.sum_le_sum fun j _ => w037031 j
    have hrw : ∑ j, (Real.pi * μ / 4 + -Real.pi * (μ / 8 * (n j : ℝ) ^ 2)) =
        -Real.pi * (μ / 4 * ∑ j, ((n j : ℝ) ^ 2 / 2 - 1)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hrw]
    have h3 : μ / 4 * ∑ j, ((n j : ℝ) ^ 2 / 2 - 1) ≤ w751500 τ v :=
      (mul_le_mul_of_nonneg_left w800715 (by positivity)).trans w540136
    nlinarith [mul_le_mul_of_nonneg_left h3 Real.pi_pos.le]
  calc ‖w302433 M P τ c n‖
      = ‖eval (w659792 c n) P‖ * Real.exp (-Real.pi * w751500 τ v) :=
        w231541 P τ c n
    _ ≤ ((∑ m ∈ P.support, ‖P.coeff m‖) * ∏ j, (|(n j : ℝ)| + 1) ^ degreeOf j P) *
        ∏ j, (Real.exp (Real.pi * μ / 4) * Real.exp (-Real.pi * (μ / 8 * (n j : ℝ) ^ 2))) :=
        mul_le_mul w724196 w354342 (Real.exp_pos _).le (by positivity)
    _ = _ := by rw [mul_assoc, ← Finset.prod_mul_distrib]

end w439130.w611278
