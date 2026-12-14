import P.M38905
import P.M31262

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857.w887204
open w772194 (v506607 w142498)

variable {X : Type} [TopologicalSpace X] {C : w166840 X 1}

omit [TopologicalSpace X] in
theorem w186714 {r : ℕ} (W : Fin r → X → ℂ) {F : Set X} (hF : F.Finite)
    (hW : ∀ x ∈ F, 0 < v728589 W x) : ∃ c : Fin r → ℂ, ∀ x ∈ F, ∑ j, c j * W j x ≠ 0 := by
  have := hF.to_subtype
  obtain ⟨l, hl⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℂ) (fun (x : F) (j : Fin r) => W j x)
    fun x hx => (hW x x.2).ne' ((w406581 _).2 hx)
  refine ⟨fun j => l fun i => if j = i then 1 else 0, fun x hx => ?_⟩
  have h := hl ⟨x, hx⟩
  rw [LinearMap.pi_apply_eq_sum_univ] at h
  simpa only [smul_eq_mul, mul_comm] using h

private theorem w218401 {r : ℕ} (c v : Fin r → ℂ) : ‖∑ j, c j * v j‖ ^ 2 ≤ w142498 c * w142498 v := by
  refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖c j‖) fun j => ‖v j‖)
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq (by simp only [norm_mul])) 2

theorem w774924 (sh : w742713) (w097175 : w110100) (hC : C.w169128) {B : X → ℝ} (hB : C.w026923 B)
    {δ : ℝ} (h : C.w580764 B δ) : 0 ≤ δ := by
  obtain ⟨r, W, hW, hB⟩ := hB
  obtain ⟨ξ, hξ⟩ := w060488 hC.1
  rw [← v728938.w640075 ξ] at hξ
  obtain ⟨c, hc⟩ := w186714 W (hC.2.2.2 fun _ => ξ 0) fun x hx => (hB x hx.1).1
  have hw : C.w418478 fun x => ∑ j, c j * W j x :=
    w573108 fun j _ => w234660 (w268897 _) (hW j)
  obtain ⟨w795580, hT⟩ := w371628 sh w097175 hC hw hξ hc
  refine w909744 sh hC w795580 h hT (c := Real.log (1 + w142498 c)) fun z hz x hx => ?_
  have w713276 : ∑ j, c j * W j x ≠ 0 := fun h0 => hz ⟨x, hx, h0⟩
  obtain ⟨hpos, w434634⟩ := hB x hx.1
  rw [w434634, ← Real.log_mul hpos.ne' (w754003 c).ne']
  refine Real.log_le_log (pow_pos (norm_pos_iff.2 w713276) 2) ((w218401 c _).trans ?_)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hpos.le

end w439130.w705092.v776857.w887204
