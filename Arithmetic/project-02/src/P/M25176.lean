import P.M26430

noncomputable section

namespace w439130.w902588.w347804

open scoped NNReal

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0}

theorem w154043 {ν : V → ℝ≥0} {r : ℕ} {e : Fin r → V} (h : w430315 b ν e) (k : Fin r) (a : Ω) :
    ν (a • e k) = b a := by
  have := h (Pi.single k a)
  simp only [Pi.single_apply, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
  rw [this]
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.le_sup_of_le (Finset.mem_univ k) (by simp))
  by_cases hi : i = k
  · simp [hi]
  · simp [hi]

theorem v743440 {s : ℕ} (M : Matrix (Fin s) (Fin s) Ω) (c : Fin s → ℝ≥0) (h : ∀ i j, b (M i j) ≤ c j) :
    b M.det ≤ ∏ j, c j := by
  rw [Matrix.det_apply]
  refine Valuation.map_sum_le _ fun π _ => ?_
  have hp : b (∏ i, M (π i) i) ≤ ∏ j, c j := by
    rw [map_prod]
    exact Finset.prod_le_prod fun i _ => h _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | h1 <;> rw [h1]
  · rwa [one_smul]
  · rwa [Units.neg_smul, one_smul, Valuation.map_neg]

end w439130.w902588.w347804

namespace w439130.w902588

open w347804
open scoped NNReal

theorem w391970 : w312671 := by
  intro _ w285982 Ω V _ _ _ b ν ν' W s l c σ hν hν' hle hc hσ hD
  obtain ⟨r, e, c', w477261, w041700, w271409, w551031⟩ := w285982 Ω V b ν ν' W hν hν'
  rw [w551031]
  set D := (Matrix.of fun i j => l j (σ i)).det
  set f : Fin r → V := fun k => c' k • e k
  have w706962 : ∀ k, e k ∈ W := fun k => w477261 ▸ Submodule.subset_span ⟨k, rfl⟩
  have w784762 : ∀ k, f k ∈ W := fun k => W.smul_mem _ (w706962 k)
  have hf1 : ∀ k, ν' (f k) = 1 := fun k => by
    simpa using w154043 w271409 k 1
  have w265974 : ∀ k, b (c' k) ≤ 1 := fun k => by
    rw [← w154043 w041700 k, ← hf1 k]
    exact hle _ (w784762 k)
  have w911698 : ∀ k, c' k ≠ 0 := fun k hk => by
    have h1 := w154043 w271409 k 1
    have h0 := w154043 w271409 k 0
    simp only [one_smul, zero_smul, map_one, map_zero] at h1 h0
    simp only [f, hk, zero_smul] at h1
    exact one_ne_zero (h1.symm.trans h0)
  have w524954 : ∀ j k, b (l j (f k)) ≤ c j := fun j k => by
    simpa [hf1 k] using (hc j).2 _ (w784762 k)
  have hS : ∀ i, ∃ S : Fin r → Ω, ∑ k, S k • e k = σ i := fun i => by
    rw [← Submodule.mem_span_range_iff_exists_fun, w477261]
    exact (hσ i).1
  choose S w693242 using hS
  have hS1 : ∀ i k, b (S i k) ≤ 1 := fun i k => by
    refine le_trans ?_ (hσ i).2
    rw [← w693242 i, w041700 (S i)]
    exact Finset.le_sup (f := fun k => b (S i k)) (Finset.mem_univ k)
  let A := Matrix.detRowAlternating.compLinearMap (LinearMap.pi l)
  have hg : ∀ g : Fin s → Fin r, Function.Injective g →
      b (A (fun i => e (g i)) * ∏ k, c' k) ≤ ∏ j, c j := by
    intro g hgi
    have w004698 : (∏ i, c' (g i)) * A (fun i => e (g i)) = A (fun i => f (g i)) := by
      rw [← smul_eq_mul]
      exact (A.toMultilinearMap.map_smul_univ _ _).symm
    rw [← Finset.prod_mul_prod_compl (Finset.univ.image g),
      Finset.prod_image fun x _ y _ h => hgi h, ← mul_assoc, mul_comm (A _), w004698, map_mul, map_prod]
    calc _ ≤ (∏ j, c j) * 1 :=
          mul_le_mul' (v743440 _ c fun i j => w524954 j (g i))
            (Finset.prod_le_one fun k _ => w265974 k)
      _ = _ := mul_one _
  have w088767 : D = ∑ g : Fin s → Fin r, (∏ i, S i (g i)) * A (fun i => e (g i)) := by
    show A σ = _
    have w413779 : σ = fun i => ∑ k, S i k • e k := funext fun i => (w693242 i).symm
    rw [w413779]
    show A.toMultilinearMap _ = _
    rw [A.toMultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [A.toMultilinearMap.map_smul_univ, smul_eq_mul]
    rfl
  have H : b (D * ∏ k, c' k) ≤ ∏ j, c j := by
    rw [w088767, Finset.sum_mul]
    refine Valuation.map_sum_le _ fun g _ => ?_
    by_cases hgi : Function.Injective g
    · rw [mul_assoc, map_mul]
      calc _ ≤ 1 * ∏ j, c j :=
            mul_le_mul' (by
              rw [map_prod]
              exact Finset.prod_le_one fun i _ => hS1 i (g i)) (hg g hgi)
        _ = _ := one_mul _
    · rw [A.map_eq_zero_of_not_injective (fun i => e (g i))
        fun h => hgi (Function.Injective.of_comp (f := e) h)]
      simp
  have w348293 : (0 : ℝ) < b D := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff b).2 hD))
  have w994046 : ∀ k, (0 : ℝ) < b (c' k) := fun k =>
    NNReal.coe_pos.2 (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff b).2 (w911698 k)))
  rw [map_mul, map_prod] at H
  have H' : (b D : ℝ) * ∏ k, (b (c' k) : ℝ) ≤ ∏ j, (c j : ℝ) := by exact_mod_cast H
  have hl := Real.log_le_log (mul_pos w348293 (Finset.prod_pos fun k _ => w994046 k)) H'
  rw [Real.log_mul w348293.ne' (Finset.prod_pos fun k _ => w994046 k).ne',
    Real.log_prod fun k _ => (w994046 k).ne',
    Real.log_prod fun j _ => (NNReal.coe_pos.2 (hc j).1).ne'] at hl
  simp only [w553964]
  rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib]
  linarith

end w439130.w902588
