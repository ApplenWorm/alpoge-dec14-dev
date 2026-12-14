import P.M54950

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w969710
open w357961 w357961.w080701 w903466
open w357961.w080701.v645675 (v272779)

namespace w252970

variable {X : Type*} [MetricSpace X] [w903466 X]

theorem w572884 (x y : X) : w225675 x ≤ w225675 y + dist x y := by
  unfold w225675
  linarith [dist_triangle x y 0]

theorem w415601 (x y : X) : w530770 x y ≤ w225675 x * w225675 y := by
  have h₁ := w572884 x y
  have h₂ := w572884 y x
  rw [dist_comm] at h₂
  have h₃ : 0 ≤ (dist x y - (w225675 x - w225675 y)) * (dist x y + (w225675 x - w225675 y)) :=
    mul_nonneg (by linarith) (by linarith)
  unfold w530770
  nlinarith

end w252970

open w252970 in
theorem w144272 : w252970 := by
  intro hT hH p _ _ V n t η l ν r e r₀ q y a σ hR hν hq he w573381
  obtain ⟨γ, μ, hγ⟩ := hT hR (by linarith) hq
  have w217079 : (0 : ℝ) < t := by linarith [hR.w641148]
  have w482674 : 3 / t ≤ 1 := by rw [div_le_one w217079]; linarith [hR.w641148]
  have w568896 : 0 ≤ 3 / t := by positivity
  have hμ : ν - 3 / t ≤ μ := by
    have h := w572884 (q σ) (γ σ)
    rw [(hq σ).1, (hγ σ).1, dist_comm] at h
    linarith [(hγ σ).2.1]
  have w714569 : 0 < μ := by linarith
  have hS : ∑ v, (μ - dist (a v) (γ (v272779 _ v))) - w469999 η l / (ν - 1) ≤
      w225675 (w512847 p (v272779 _) a σ) := by
    have h := ((hγ σ).2.2 a fun v => (w573381 v).2.2.1).trans (w415601 _ _)
    rw [(hγ σ).1, mul_comm (w225675 _)] at h
    exact le_of_mul_le_mul_left h w714569
  have w925635 : ∀ v, w225675 (a v) - μ + dist (a v) (γ (v272779 _ v)) ≤
      if (v : ℕ) < 2 then 2 * e + 2 * r₀ else e ^ 2 / ν + 2 * r₀ := by
    intro v
    obtain ⟨hy, w415551, -, ha⟩ := w573381 v
    obtain ⟨w104049, w104840, -⟩ := hγ (v272779 _ v)
    have w516914 := (hq (v272779 _ v)).1
    have w187941 : dist (y v) (γ (v272779 _ v)) ≤ e - 1 + 3 / t := by
      linarith [dist_triangle (y v) (q (v272779 _ v)) (γ (v272779 _ v)), dist_comm (q (v272779 _ v)) (γ (v272779 _ v))]
    have hay := w572884 (a v) (v467792 v • y v)
    have w626393 := dist_triangle (a v) (v467792 v • y v) (γ (v272779 _ v))
    unfold v467792 at hay w626393 ha
    split_ifs at hay w626393 ha ⊢ with w291978
    · rw [one_smul] at hay w626393 ha
      have hr := w572884 (y v) (q (v272779 _ v))
      rw [hy, w516914] at hr
      rw [hy] at hay
      linarith
    · have w117673 := hH (γ (v272779 _ v)) (y v) e ν (by linarith) (by linarith) (by rw [w104049]; linarith)
      rw [w903466.w889675, hy] at hay
      rw [hy] at w117673
      push_cast at hay w117673
      linarith
  have hsum : ∑ v : Fin (w124642 t + 2), (w225675 (a v) - μ + dist (a v) (γ (v272779 _ v))) ≤
      2 * (2 * e + 2 * r₀) + w124642 t * (e ^ 2 / ν + 2 * r₀) := by
    refine (Finset.sum_le_sum fun v _ => w925635 v).trans (le_of_eq ?_)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hsplit : ∑ v, w225675 (a v) - ∑ v, (μ - dist (a v) (γ (v272779 _ v))) =
      ∑ v, (w225675 (a v) - μ + dist (a v) (γ (v272779 _ v))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have w351366 : w053433 t η l ν e (2 * r₀) =
      w469999 η l / (ν - 1) + (2 * (2 * e + 2 * r₀) + w124642 t * (e ^ 2 / ν + 2 * r₀)) := by
    unfold w053433
    ring
  rw [w351366]
  linarith

end w439130.E.w969710
