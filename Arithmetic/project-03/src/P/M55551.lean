module
public import P.M75280

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField Polynomial

private theorem w439816 {K : Type} [Field K] [NumberField K]
    (v : FinitePlace K) {x : K} (hx : IsIntegral ℤ x) : v x ≤ 1 := by
  obtain ⟨y, rfl⟩ : ∃ y : 𝓞 K, (y : K) = x := ⟨⟨x, hx⟩, rfl⟩
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply]
  exact FinitePlace.norm_le_one K _ y

private theorem w343847 {K : Type} [Field K] [NumberField K] {n : ℕ} (x : Fin n → K)
    (hfin : ∀ (v : FinitePlace K) i, v (x i) ≤ 1) {B : ℝ} (hB : 1 ≤ B)
    (hinf : ∀ (w : InfinitePlace K) i, w (x i) ≤ B) : w819823 x ≤ Real.log B := by
  classical
  unfold w819823 v818239
  set y : Fin (n + 1) → K := Fin.cons 1 x with hy
  have w179759 : ∀ v : FinitePlace K, w369295 v y = 1 := by
    intro v
    unfold w369295
    apply le_antisymm
    · apply ciSup_le
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [y]
      · simpa [y] using hfin v i
    · have hb : BddAbove (Set.range fun i => v (y i)) := (Set.finite_range _).bddAbove
      exact le_ciSup_of_le hb 0 (by simp [y])
  have w886314 : ∀ w : InfinitePlace K, 1 ≤ w467041 w y ∧ w467041 w y ≤ B := by
    intro w
    unfold w467041
    constructor
    · have hb : BddAbove (Set.range fun i => w (y i)) := (Set.finite_range _).bddAbove
      exact le_ciSup_of_le hb 0 (by simp [y])
    · apply ciSup_le
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa [y] using hB
      · simpa [y] using hinf w i
  have hfp : (∏ᶠ v : FinitePlace K, w369295 v y) = 1 := by
    simp only [w179759, finprod_one]
  have hrel : w126728 y ≤ B ^ Module.finrank ℚ K := by
    unfold w126728
    rw [hfp, mul_one, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    have hnn : ∀ w : InfinitePlace K, 0 ≤ w467041 w y := fun w => by linarith [(w886314 w).1]
    gcongr with w hw <;>
      first | exact (w886314 w).2 | exact hnn w | (intro i _; exact pow_nonneg (hnn i) _)
  have w188747 : 0 < w126728 y := by
    unfold w126728
    rw [hfp, mul_one]
    exact Finset.prod_pos (fun w _ => pow_pos (by linarith [(w886314 w).1]) _)
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  rw [div_le_iff₀ hd]
  calc Real.log (w126728 y) ≤ Real.log (B ^ Module.finrank ℚ K) := Real.log_le_log w188747 hrel
    _ = Module.finrank ℚ K * Real.log B := Real.log_pow _ _
    _ = Real.log B * Module.finrank ℚ K := mul_comm _ _


theorem w275519 : w115898 := by
  intro K _ _ n R x hR hx
  refine w343847 x (fun v i => w439816 v (hx i).1) hR
    (fun w i => ?_)
  rw [← w.norm_embedding_eq]
  exact (hx i).2 w.embedding

end w439130.v447140.v804606
