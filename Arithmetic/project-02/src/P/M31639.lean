import P.M24936

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

theorem w158083 : w520656 := by
  intro sh lm n X _ U ι _ f m w545084 r b hU hf hr hb ξ
  have h₀ := hb w545084 (mem_closedBall_self hr.le)
  have hb₀ : 0 ≤ b := le_trans (finsum_nonneg fun x => finsum_nonneg fun _ => w584610 _) h₀.2
  by_cases hξ : MvPolynomial.eval ξ U.Δ = 0
  · rw [w266021 hU hξ, finsum_mem_empty]
    positivity
  rcases le_or_gt ‖ξ - w545084‖ r with hle | hlt
  · exact (hb ξ (mem_closedBall_iff_norm.2 hle)).2.trans (le_mul_of_one_le_right hb₀ (one_le_pow₀ (le_max_left _ _)))
  set t := ‖ξ - w545084‖ / r with ht
  have ht₁ : 1 ≤ t := (one_le_div hr).2 hlt.le
  have ht₀ : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (one_pos.trans_le ht₁).ne'
  have w147913 : ‖(t : ℂ)‖ = t := Complex.norm_of_nonneg (zero_le_one.trans ht₁)
  set v := (t : ℂ)⁻¹ • (ξ - w545084) with w573381
  have w865778 : ‖v‖ = r := by
    have := (hr.trans hlt).ne'
    rw [w573381, norm_smul, norm_inv, w147913, ht]
    field_simp
  have w660186 : ∀ s : ℂ, ‖s‖ ≤ 1 → w545084 + s • v ∈ closedBall w545084 r := fun s hs => by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, w865778]
    exact mul_le_of_le_one_left hr.le hs
  have he : w545084 + (t : ℂ) • v = ξ := by rw [w573381, smul_inv_smul₀ ht₀, add_sub_cancel]
  have hT := w445731.w827818 h₀.1 v
  obtain ⟨C, hC⟩ := w445731.w886382 sh hU hf w545084 v
  have key := lm hT.toFinset (fun s => ∑ᶠ x ∈ U.v288850 (w545084 + s • v), v728589 f x) m b C
    (fun s hs => not_le.1 fun h => (hb _ (w660186 s h)).1 (hT.mem_toFinset.1 hs))
    (fun s hs => w445731.w674333 sh hU (fun i => (hf i).1) w545084 v fun h => hs (hT.mem_toFinset.2 h))
    (fun s _ => hC s) (fun s hs => (hb _ (w660186 s hs.le)).2) t
    (fun h => hξ (he ▸ hT.mem_toFinset.1 h)) (w147913.symm ▸ ht₁)
  rwa [he, w147913, ← max_eq_right ht₁] at key

end w439130.w705092.v776857
