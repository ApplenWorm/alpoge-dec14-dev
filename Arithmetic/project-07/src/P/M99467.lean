module
public import P.M38232
public import P.M90175

@[expose] public section

open UpperHalfPlane Complex
open scoped MatrixGroups Manifold

noncomputable section

namespace UpperHalfPlane

open MeasureTheory
open scoped Pointwise

private lemma v947779 (γ : SL(2, ℤ)) (z : ℍ) :
    γ • z = (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ : SL(2, ℝ)) • z := by
  rw [UpperHalfPlane.ext_iff, coe_specialLinearGroup_apply, coe_specialLinearGroup_apply]
  simp

private lemma w497092 (γ : SL(2, ℤ)) (x y : ℍ) : dist (γ • x) (γ • y) = dist x y := by
  rw [v947779 γ x, v947779 γ y]
  exact dist_smul _ _ _

private lemma w568889 (γ : SL(2, ℤ)) :
    γ • Metric.ball w409926 (1 / 5) = Metric.ball (γ • w409926) (1 / 5) := by
  ext ζ
  rw [Set.mem_smul_set_iff_inv_smul_mem, Metric.mem_ball, Metric.mem_ball,
    ← w497092 γ, smul_inv_smul]

open Classical in
private lemma w781376 (t : Finset SL(2, ℤ)) (ζ : ℍ) :
    (t.filter fun γ => ζ ∈ Metric.ball (γ • w409926) (1 / 5)).card ≤ 2 := by
  set S := t.filter fun γ => ζ ∈ Metric.ball (γ • w409926) (1 / 5)
  rcases S.eq_empty_or_nonempty with hS | ⟨γ₀, w730233⟩
  · rw [hS]
    simp
  have hsub : S ⊆ {γ₀, γ₀ * -1} := by
    intro γ hγ
    have h0 := (Finset.mem_filter.mp w730233).2
    have h1 := (Finset.mem_filter.mp hγ).2
    rw [Metric.mem_ball] at h0 h1
    have hlt : dist w409926 ((γ₀⁻¹ * γ) • w409926) < 2 / 5 := by
      rw [← w497092 γ₀, mul_smul, smul_inv_smul]
      calc dist (γ₀ • w409926) (γ • w409926)
          ≤ dist ζ (γ₀ • w409926) + dist ζ (γ • w409926) :=
            dist_triangle_left _ _ _
        _ < 2 / 5 := by linarith
    have hfix : (γ₀⁻¹ * γ) • w409926 = w409926 := by
      by_contra w713276
      exact absurd (w627477 w713276) (not_le.mpr hlt)
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases (w933302 _).mp hfix with h | h
    · left
      rw [inv_mul_eq_iff_eq_mul, mul_one] at h
      exact h
    · right
      exact inv_mul_eq_iff_eq_mul.mp h
  calc S.card ≤ ({γ₀, γ₀ * -1} : Finset SL(2, ℤ)).card := Finset.card_le_card hsub
    _ ≤ ({γ₀ * -1} : Finset SL(2, ℤ)).card + 1 := Finset.card_insert_le _ _
    _ = 2 := by simp

private lemma w786571 (t : Finset SL(2, ℤ)) (U : ℍ → ENNReal) (ζ : ℍ) :
    ∑ γ ∈ t, (Metric.ball (γ • w409926) (1 / 5)).indicator U ζ ≤ 2 * U ζ := by
  classical
  simp only [Set.indicator_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  gcongr
  convert (Nat.cast_le (α := ENNReal)).mpr (w781376 t ζ)

private lemma w803995 {s B : Set ℍ} (hs : MeasurableSet s) (hsB : s ⊆ B)
    (U : ℍ → ENNReal) : ∫⁻ ζ in s, U ζ = ∫⁻ ζ in B, s.indicator U ζ := by
  rw [lintegral_indicator hs, Measure.restrict_restrict hs, Set.inter_eq_left.mpr hsB]

private lemma w875048 {ι : Type*} (s : Finset ι) (μ : Measure ℍ) (f : ι → ℍ → ENNReal) :
    ∑ i ∈ s, ∫⁻ ζ, f i ζ ∂μ ≤ ∫⁻ ζ, ∑ i ∈ s, f i ζ ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

theorem w674745 (t : Finset SL(2, ℤ)) {z : ℍ} {ρ : ℝ}
    (ht : ∀ γ ∈ t, dist z (γ • w409926) + 1 / 5 ≤ ρ) (U : ℍ → ENNReal) :
    ∑ γ ∈ t, ∫⁻ ζ in Metric.ball w409926 (1 / 5), U (γ • ζ)
        ≤ 2 * ∫⁻ ζ in Metric.ball z ρ, U ζ := by
  have hγ : ∀ γ ∈ t, ∫⁻ ζ in Metric.ball w409926 (1 / 5), U (γ • ζ) =
      ∫⁻ ζ in Metric.ball z ρ, (Metric.ball (γ • w409926) (1 / 5)).indicator U ζ := by
    intro γ hγt
    rw [← w942814, w568889]
    refine w803995 Metric.isOpen_ball.measurableSet ?_ U
    exact Metric.ball_subset_ball' (by rw [dist_comm]; linarith [ht γ hγt])
  rw [Finset.sum_congr rfl hγ]
  calc ∑ γ ∈ t, ∫⁻ ζ in Metric.ball z ρ, (Metric.ball (γ • w409926) (1 / 5)).indicator U ζ
      ≤ ∫⁻ ζ in Metric.ball z ρ, ∑ γ ∈ t, (Metric.ball (γ • w409926) (1 / 5)).indicator U ζ :=
        w875048 _ _ _
    _ ≤ ∫⁻ ζ in Metric.ball z ρ, 2 * U ζ := lintegral_mono (w786571 t U)
    _ = 2 * ∫⁻ ζ in Metric.ball z ρ, U ζ := lintegral_const_mul' _ _ (by norm_num)

end UpperHalfPlane
