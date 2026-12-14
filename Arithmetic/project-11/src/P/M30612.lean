import P.M96122
section

noncomputable section
namespace w403962.w560503
open w439130 w439130.v447140 w439130.v447140.v804606
open _root_.NumberField

variable {K : Type} [Field K] [NumberField K]

theorem w584300 {n : ℕ} (f : Fin (n + 1) → ℝ) (hf : ∀ j, 0 ≤ f j) :
    ⨆ i : Fin n, f i.succ ≤ ⨆ j, f j :=
  Real.iSup_le (fun i => le_ciSup (Finite.bddAbove_range f) i.succ) (Real.iSup_nonneg hf)

theorem w126694 (w : InfinitePlace K) {n : ℕ} (x : Fin n → K) : 0 ≤ w467041 w x :=
  Real.iSup_nonneg fun _ => apply_nonneg w _

theorem w980710 (v : FinitePlace K) {n : ℕ} (x : Fin n → K) : 0 ≤ w369295 v x :=
  Real.iSup_nonneg fun _ => apply_nonneg v _

theorem w923535 (w : InfinitePlace K) {n : ℕ} (x : Fin n → K) :
    w467041 w x ≤ w467041 w (Fin.cons 1 x : Fin (n + 1) → K) := by
  have h := w584300 (fun j => w ((Fin.cons 1 x : Fin (n + 1) → K) j))
    (fun _ => apply_nonneg w _)
  unfold w467041
  simpa only [Fin.cons_succ] using h

theorem w638826 (v : FinitePlace K) {n : ℕ} (x : Fin n → K) :
    w369295 v x ≤ w369295 v (Fin.cons 1 x : Fin (n + 1) → K) := by
  have h := w584300 (fun j => v ((Fin.cons 1 x : Fin (n + 1) → K) j))
    (fun _ => apply_nonneg v _)
  unfold w369295
  simpa only [Fin.cons_succ] using h

omit [NumberField K] in
private theorem w064764 (w : InfinitePlace K) {n : ℕ} (x : Fin n → K) :
    1 ≤ w467041 w (Fin.cons 1 x : Fin (n + 1) → K) := by
  have h := le_ciSup (Finite.bddAbove_range (fun j => w ((Fin.cons 1 x : Fin (n + 1) → K) j))) 0
  unfold w467041
  simpa only [Fin.cons_zero, map_one] using h

private theorem w059262 (v : FinitePlace K) {n : ℕ} (x : Fin n → K) :
    1 ≤ w369295 v (Fin.cons 1 x : Fin (n + 1) → K) := by
  have h := le_ciSup (Finite.bddAbove_range (fun j => v ((Fin.cons 1 x : Fin (n + 1) → K) j))) 0
  unfold w369295
  simpa only [Fin.cons_zero, map_one] using h

theorem w064246 {n : ℕ} (x : Fin n → K) :
    (fun v : FinitePlace K => w369295 v (Fin.cons 1 x : Fin (n + 1) → K)).HasFiniteMulSupport := by
  have hfin : (⋃ i : Fin n, {v : FinitePlace K | x i ≠ 0 ∧ v (x i) ≠ 1}).Finite := by
    refine Set.finite_iUnion fun i => ?_
    by_cases hi : x i = 0
    · simp [hi]
    · exact (FinitePlace.hasFiniteMulSupport hi).subset fun v w573381 => w573381.2
  refine hfin.subset fun v w573381 => ?_
  by_contra hno
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_and, not_not] at hno
  apply w573381
  refine le_antisymm ?_ (w059262 v x)
  unfold w369295
  refine Real.iSup_le (fun j => ?_) zero_le_one
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
  · simp only [Fin.cons_zero, map_one, le_refl]
  · rw [Fin.cons_succ]
    by_cases hi : x i = 0
    · simp [hi]
    · exact (hno i hi).le

theorem w372694 {n : ℕ} (x : Fin n → K) :
    ∏ᶠ v : FinitePlace K, w369295 v x ≤ ∏ᶠ v : FinitePlace K, w369295 v (Fin.cons 1 x : Fin (n + 1) →
        K) := by
  by_cases hf : (fun v : FinitePlace K => w369295 v x).HasFiniteMulSupport
  · exact finprod_le_finprod₀ hf (fun v => w980710 v x) (w064246 x)
      fun v => w638826 v x
  · rw [finprod_of_not_hasFiniteMulSupport hf]
    exact one_le_finprod fun v => w059262 v x

theorem w662281 {n : ℕ} (x : Fin n → K) : 0 ≤ w126728 x :=
  mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (w126694 w x) _)
    (finprod_nonneg fun v => w980710 v x)

private theorem w088032 {n : ℕ} (x : Fin n → K) : 1 ≤ w126728 (Fin.cons 1 x : Fin (n + 1) →
    K) :=
  one_le_mul_of_one_le_of_one_le (Finset.one_le_prod₀ fun w _ => one_le_pow₀ (w064764 w x))
    (one_le_finprod fun v => w059262 v x)

theorem w552167 {n : ℕ} (x : Fin n → K) : w126728 x ≤ w126728 (Fin.cons 1 x : Fin (n + 1) →
    K) :=
  mul_le_mul
    (Finset.prod_le_prod₀ (fun w _ => pow_nonneg (w126694 w x) _)
      fun w _ => pow_le_pow_left₀ (w126694 w x) (w923535 w x) _)
    (w372694 x) (finprod_nonneg fun v => w980710 v x)
    (Finset.prod_nonneg fun w _ => pow_nonneg (w126694 w _) _)

private theorem w355536 {n : ℕ} (l : Fin n → K) : 0 ≤ w819823 l :=
  div_nonneg (Real.log_nonneg (w088032 l)) (Nat.cast_nonneg _)

theorem w377196 {n : ℕ} (l : Fin n → K) : v818239 l ≤ w819823 l := by
  unfold w819823 v818239
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rcases (w662281 l).eq_or_lt with h | h
  · rw [← h, Real.log_zero]
    exact Real.log_nonneg (w088032 l)
  · exact Real.log_le_log h (w552167 l)

theorem w645750 : w672945 := by
  intro K _ _ n R L T
  refine ⟨Real.iSup_nonneg fun r => w355536 (L r), ?_, ?_,
    fun r => (w377196 (L r)).trans (by
      unfold w224273
      exact le_ciSup (Finite.bddAbove_range fun r => w819823 (L r)) r)⟩
  · refine Real.log_nonneg ?_
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  · refine Real.log_nonneg (Finset.one_le_prod₀ fun v _ => ?_)
    exact Nat.one_le_cast.mpr
      (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.maximalIdeal.ne_bot))

end w403962.w560503
