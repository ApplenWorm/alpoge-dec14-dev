import Mathlib
import P.M35830

set_option autoImplicit false
noncomputable section
namespace w581521.w926680
open Matrix

theorem w212973 {n : ℕ} (Q : w427199 n ℝ) (hQ : Q.PosSemidef) :
    ∃ B : w427199 n ℝ, ∀ v : w295602 n ℝ, v ⬝ᵥ Q *ᵥ v = (B *ᵥ v) ⬝ᵥ (B *ᵥ v) := by
  classical
  have hspec := hQ.1.spectral_theorem
  set U : Matrix (Fin n) (Fin n) ℝ := (hQ.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) with hU
  set Dg : Matrix (Fin n) (Fin n) ℝ := diagonal (fun i => √(hQ.1.eigenvalues i)) with w105040
  have hst : (star U)ᵀ = U := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_transpose]
  have w065424 : Dg * Dg = diagonal (RCLike.ofReal ∘ hQ.1.eigenvalues) := by
    rw [w105040, diagonal_mul_diagonal]
    congr 1
    funext i
    simp [Real.mul_self_sqrt (hQ.eigenvalues_nonneg i)]
  have w808111 : (Dg * star U)ᵀ * (Dg * star U) = Q := by
    conv_rhs => rw [hspec]
    rw [Unitary.conjStarAlgAut_apply, transpose_mul, hst, w105040, diagonal_transpose, ← w105040]
    rw [← w065424]
    simp only [Matrix.mul_assoc]
    rfl
  refine ⟨Dg * star U, fun v => ?_⟩
  conv_lhs => rw [← w808111]
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem w515751 : w879153 := by
  intro n Q R s hQ hR hs
  obtain ⟨B, hB⟩ := w212973 Q hQ.posSemidef
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [pow_zero]
    have : s.card ≤ 1 := Finset.card_le_one.2 (fun a _ b _ => Subsingleton.elim a b)
    exact_mod_cast this
  · set f : w295602 n ℝ → EuclideanSpace ℝ (Fin n) := fun v => WithLp.toLp 2 (B *ᵥ v) with hf
    have hnorm : ∀ v, ‖f v‖ ^ 2 = v ⬝ᵥ Q *ᵥ v := by
      intro v
      rw [hB v, EuclideanSpace.norm_sq_eq]
      simp [hf, dotProduct, Real.norm_eq_abs, sq]
    have hsub : ∀ v w, f v - f w = f (v - w) := by
      intro v w
      simp [hf, mulVec_sub]
    have hle : ∀ v ∈ s, ‖f v‖ ≤ R := by
      intro v w573381
      have h1 := (hs v w573381).1
      rw [← hnorm] at h1
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hR two_ne_zero).1 h1
    have hsep : ∀ v ∈ s, ∀ w ∈ s, v ≠ w → 1 ≤ ‖f v - f w‖ := by
      intro v w573381 w hw hvw
      have h1 := (hs v w573381).2 w hw hvw
      rw [← hnorm, ← hsub] at h1
      nlinarith [norm_nonneg (f v - f w)]
    have hdisj : Set.PairwiseDisjoint (↑s : Set (w295602 n ℝ)) (fun v => Metric.ball (f v) (1 / 2)) := by
      intro v w573381 w hw hvw
      refine Set.disjoint_left.2 (fun x hx1 hx2 => ?_)
      have h1 := hsep v w573381 w hw hvw
      rw [Metric.mem_ball] at hx1 hx2
      have h2 : ‖f v - f w‖ ≤ dist x (f v) + dist x (f w) := by
        rw [← dist_eq_norm]; exact dist_triangle_left _ _ _
      linarith
    have w330307 : (⋃ v ∈ s, Metric.ball (f v) (1 / 2)) ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R + 1 / 2) := by
      intro x hx
      simp only [Set.mem_iUnion] at hx
      obtain ⟨v, w573381, hx⟩ := hx
      rw [Metric.mem_ball] at hx ⊢
      have h1 := hle v w573381
      calc dist x 0 ≤ dist x (f v) + dist (f v) 0 := dist_triangle _ _ _
        _ < 1 / 2 + R := by rw [dist_zero_right]; linarith
        _ = R + 1 / 2 := by ring
    have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
    have : Nontrivial (EuclideanSpace ℝ (Fin n)) := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    set μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)) := MeasureTheory.volume with hμ
    have hmeas := MeasureTheory.measure_mono (μ := μ) w330307
    rw [MeasureTheory.measure_biUnion_finset hdisj (fun v _ => Metric.isOpen_ball.measurableSet)] at hmeas
    rw [Finset.sum_congr rfl (fun v _ => MeasureTheory.Measure.addHaar_ball μ (f v) (by norm_num : (0 : ℝ) ≤ 1 / 2)),
      MeasureTheory.Measure.addHaar_ball μ 0 (by linarith : (0 : ℝ) ≤ R + 1 / 2), Finset.sum_const, nsmul_eq_mul, hfr,
      ← mul_assoc] at hmeas
    have hV0 : μ (Metric.ball 0 1) ≠ 0 := (Metric.measure_ball_pos μ 0 one_pos).ne'
    have w509353 : μ (Metric.ball 0 1) ≠ ⊤ := (MeasureTheory.measure_ball_lt_top (μ := μ) (x := 0) (r := 1)).ne
    have key : (s.card : ENNReal) * ENNReal.ofReal ((1 / 2) ^ n) ≤ ENNReal.ofReal ((R + 1 / 2) ^ n) := by
      exact (ENNReal.mul_le_mul_iff_left hV0 w509353).1 hmeas
    clear hmeas
    have hmeas := key
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hmeas
    have e1 : (2 * R + 1) ^ n = (R + 1 / 2) ^ n * 2 ^ n := by rw [← mul_pow]; ring_nf
    have e2 : (s.card : ℝ) = s.card * (1 / 2) ^ n * 2 ^ n := by
      rw [mul_assoc, ← mul_pow]; norm_num
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right hmeas (by positivity)

end w581521.w926680
