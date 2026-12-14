module
public import P.M33259

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

variable {K : Type} [Field K] [NumberField K]

open Classical in
theorem w451698 (T : Finset (FinitePlace K)) (v : FinitePlace K) :
    Real.log (w285502 (insert v T)) ≤
      Real.log (w285502 T) + Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
  have hN : ∀ v' : FinitePlace K, (1 : ℝ) ≤ (Ideal.absNorm v'.maximalIdeal.asIdeal : ℝ) := fun v' =>
    Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr
      (Ideal.absNorm_eq_zero_iff.not.mpr v'.maximalIdeal.ne_bot))
  have hpos : 0 < w285502 T := Finset.prod_pos fun v' _ => one_pos.trans_le (hN v')
  by_cases w573381 : v ∈ T
  · rw [Finset.insert_eq_of_mem w573381]
    linarith [Real.log_nonneg (hN v)]
  · unfold w285502 at hpos ⊢
    rw [Finset.prod_insert w573381, Real.log_mul (one_pos.trans_le (hN v)).ne' hpos.ne']
    linarith

open Classical in
theorem w941993 : w855347 := by
  intro K _ _ m hm y hy hu T hT v
  have hm0 : 0 < m := by omega
  haveI : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  obtain ⟨l₀, hl₀⟩ : ∃ l, v (y l) = w369295 v y := exists_eq_ciSup_of_finite
  have hT' : ∀ v' : FinitePlace K, (∃ l l', v' (y l) ≠ v' (y l')) → v' ∈ insert v T :=
    fun v' h => Finset.mem_insert_of_mem (hT v' h)
  refine ⟨fun _ => (0 : Fin (m + 1)).succAbove,
    fun v' => (if v' = v then l₀.succ else 0 : Fin (m + 1)).succAbove,
    ⟨fun _ => w446269 m 0,
      fun _ _ => w446269 m _⟩, ?_, w451698 T v⟩
  have hinf : ∀ w : InfinitePlace K, ∑ i : Fin m,
      (w.mult : ℝ) * Real.log (w467041 w y / w (w865166 m ((0 : Fin (m + 1)).succAbove i) ⬝ᵥ y)) =
      ∑ j : Fin m, (w.mult : ℝ) * Real.log (w467041 w y / w (y j)) := by
    intro w
    simp only [Fin.succAbove_zero_apply, w679407]
  have hfin : ∀ v' : FinitePlace K, ∑ i : Fin m, Real.log (w369295 v' y /
      v' (w865166 m ((if v' = v then l₀.succ else 0 : Fin (m + 1)).succAbove i) ⬝ᵥ y)) =
      ∑ j : Fin m, Real.log (w369295 v' y / v' (y j)) +
        if v' = v then Real.log (w369295 v y / v (∑ l, y l)) else 0 := by
    intro v'
    have h := w596312
      (fun r => Real.log (w369295 v' y / v' (w865166 m r ⬝ᵥ y))) (if v' = v then l₀.succ else 0)
    rw [h]
    simp only [w679407, w398658]
    by_cases w573381 : v' = v
    · rw [if_pos w573381, if_pos w573381, w573381, w679407, ← hl₀,
        div_self ((FinitePlace.pos_iff (w := v)).mpr (hy l₀)).ne', Real.log_one, sub_zero]
    · rw [if_neg w573381, if_neg w573381, w398658, sub_self]
  have key := w504821 y hy (insert v T) hT' hm0
  unfold w032363 v818239
  simp only [hinf, hfin]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_insert_self v T), ← add_assoc, key]
  apply le_of_eq
  ring

end w439130.v447140.v804606
