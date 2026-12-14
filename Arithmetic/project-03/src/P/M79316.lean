module
public import P.M48537

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem w058272 {n : ℕ} (x : Fin n → ℤ) (i : Fin n) : |(x i : ℝ)| ≤ w646365 x :=
  Finite.le_ciSup_of_le (f := fun j => |(x j : ℝ)|) i le_rfl

private theorem w856522 {n : ℕ} {x : Fin n → ℤ} (hx : x ≠ 0) : 1 ≤ w646365 x := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  have h1 : (1 : ℝ) ≤ |(x j : ℝ)| := by
    have : (1 : ℤ) ≤ |x j| := Int.one_le_abs hj
    exact_mod_cast this
  exact h1.trans (w058272 x j)

private theorem w356461 {n : ℕ} {x : Fin n → ℤ} (hx : x ≠ 0) :
    1 ≤ (n : ℝ) * w646365 x := by
  obtain ⟨j, _⟩ := Function.ne_iff.mp hx
  have hn : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (Fin.pos j).ne')
  exact one_le_mul_of_one_le_of_one_le hn (w856522 hx)

private theorem w126694 {m : ℕ} (w : InfinitePlace K) (y : Fin m → K) : 0 ≤ w467041 w y :=
  Real.iSup_nonneg fun i => apply_nonneg w (y i)

private theorem w980710 {m : ℕ} (v : FinitePlace K) (y : Fin m → K) : 0 ≤ w369295 v y :=
  Real.iSup_nonneg fun i => apply_nonneg v (y i)

private theorem w064764 {m : ℕ} (w : InfinitePlace K) (y : Fin m → K) :
    1 ≤ w467041 w (Fin.cons 1 y : Fin (m + 1) → K) :=
  Finite.le_ciSup_of_le (f := fun i => w ((Fin.cons 1 y : Fin (m + 1) → K) i)) 0 (by simp)

private theorem w059262 {m : ℕ} (v : FinitePlace K) (y : Fin m → K) :
    1 ≤ w369295 v (Fin.cons 1 y : Fin (m + 1) → K) :=
  Finite.le_ciSup_of_le (f := fun i => v ((Fin.cons 1 y : Fin (m + 1) → K) i)) 0 (by simp)

private theorem w842248 {m : ℕ} (w : InfinitePlace K) (y : Fin m → K) (i : Fin m) :
    w (y i) ≤ w467041 w (Fin.cons 1 y : Fin (m + 1) → K) :=
  Finite.le_ciSup_of_le (f := fun j => w ((Fin.cons 1 y : Fin (m + 1) → K) j)) i.succ
    (by rw [Fin.cons_succ])

private theorem w351146 {m : ℕ} (v : FinitePlace K) (y : Fin m → K) (i : Fin m) :
    v (y i) ≤ w369295 v (Fin.cons 1 y : Fin (m + 1) → K) :=
  Finite.le_ciSup_of_le (f := fun j => v ((Fin.cons 1 y : Fin (m + 1) → K) j)) i.succ
    (by rw [Fin.cons_succ])

private theorem w269590 {n : ℕ} (w : InfinitePlace K) (α : Fin n → K) {x : Fin n → ℤ}
    (hx : x ≠ 0) :
    w467041 w (Fin.cons 1 ![∑ i, α i * (x i : K)] : Fin (1 + 1) → K) ≤
      (n * w646365 x) * w467041 w (Fin.cons 1 α : Fin (n + 1) → K) := by
  have hc := w356461 hx
  have hM := w064764 w α
  refine ciSup_le fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero, map_one]
    exact one_le_mul_of_one_le_of_one_le hc hM
  · simp only [Fin.cons_succ, Matrix.cons_val_fin_one]
    calc w (∑ i, α i * (x i : K)) ≤ ∑ i, w (α i * (x i : K)) := w.1.sum_le _ _
      _ ≤ ∑ _i : Fin n, w467041 w (Fin.cons 1 α : Fin (n + 1) → K) * w646365 x := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [map_mul, InfinitePlace.map_intCast, Int.norm_eq_abs]
        exact mul_le_mul (w842248 w α i) (w058272 x i) (abs_nonneg _)
          (w126694 _ _)
      _ = (n * w646365 x) * w467041 w (Fin.cons 1 α : Fin (n + 1) → K) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private theorem w038133 {n : ℕ} (v : FinitePlace K) (α : Fin n → K) (x : Fin n → ℤ) :
    w369295 v (Fin.cons 1 ![∑ i, α i * (x i : K)] : Fin (1 + 1) → K) ≤
      w369295 v (Fin.cons 1 α : Fin (n + 1) → K) := by
  have w573381 : IsNonarchimedean (v : K → ℝ) := fun a b => FinitePlace.add_le v a b
  refine ciSup_le fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero, map_one]
    exact w059262 v α
  · simp only [Fin.cons_succ, Matrix.cons_val_fin_one]
    refine (IsNonarchimedean.apply_sum_univ_le w573381).trans (Real.iSup_le (fun i => ?_)
      (w980710 _ _))
    have hxi : v ((x i : ℤ) : K) ≤ 1 :=
      IsNonarchimedean.apply_intCast_le_one (by simp) (map_one v) (fun a => map_neg_eq_map v a) w573381
    rw [map_mul]
    calc v (α i) * v ((x i : ℤ) : K) ≤ v (α i) * 1 :=
          mul_le_mul_of_nonneg_left hxi (apply_nonneg v _)
      _ ≤ w369295 v (Fin.cons 1 α : Fin (n + 1) → K) := by
        rw [mul_one]
        exact w351146 v α i

private theorem w064246 {m : ℕ} (y : Fin m → K) :
    (fun v : FinitePlace K => w369295 v (Fin.cons 1 y : Fin (m + 1) → K)).HasFiniteMulSupport := by
  have h : (fun v : FinitePlace K => w369295 v (Fin.cons 1 y : Fin (m + 1) → K)) =
      fun v => ⨆ i : Fin (m + 1), max (v ((Fin.cons 1 y : Fin (m + 1) → K) i)) 1 := by
    funext v
    apply le_antisymm
    · exact ciSup_mono (Finite.bddAbove_range _) fun i => le_max_left _ _
    · exact ciSup_le fun i => max_le (Finite.le_ciSup_of_le i le_rfl) (w059262 v y)
  rw [h]
  refine Function.HasFiniteMulSupport.iSup fun i => ?_
  rcases eq_or_ne ((Fin.cons 1 y : Fin (m + 1) → K) i) 0 with h0 | h0
  · simp only [h0, map_zero]
    have : max (0 : ℝ) 1 = 1 := max_eq_right zero_le_one
    simp only [this]
    exact Function.hasFiniteMulSupport_one
  · exact (FinitePlace.hasFiniteMulSupport h0).max Function.hasFiniteMulSupport_one

private theorem w159267 {m : ℕ} (y : Fin m → K) :
    0 < w126728 (Fin.cons 1 y : Fin (m + 1) → K) := by
  unfold w126728
  refine mul_pos (Finset.prod_pos fun w _ => pow_pos ?_ _) ?_
  · exact lt_of_lt_of_le zero_lt_one (w064764 w y)
  · exact lt_of_lt_of_le zero_lt_one (one_le_finprod fun v => w059262 v y)

private theorem w861060 {n : ℕ} (α : Fin n → K) {x : Fin n → ℤ} (hx : x ≠ 0) :
    w126728 (Fin.cons 1 ![∑ i, α i * (x i : K)] : Fin (1 + 1) → K) ≤
      ((n : ℝ) * w646365 x) ^ Module.finrank ℚ K * w126728 (Fin.cons 1 α : Fin (n + 1) → K) := by
  have hc : 0 ≤ (n : ℝ) * w646365 x := zero_le_one.trans (w356461 hx)
  unfold w126728
  have w075085 : (∏ w : InfinitePlace K,
      w467041 w (Fin.cons 1 ![∑ i, α i * (x i : K)] : Fin (1 + 1) → K) ^ w.mult) ≤
      ((n : ℝ) * w646365 x) ^ Module.finrank ℚ K *
        ∏ w : InfinitePlace K, w467041 w (Fin.cons 1 α : Fin (n + 1) → K) ^ w.mult := by
    calc (∏ w : InfinitePlace K,
          w467041 w (Fin.cons 1 ![∑ i, α i * (x i : K)] : Fin (1 + 1) → K) ^ w.mult)
        ≤ ∏ w : InfinitePlace K,
          ((n * w646365 x) * w467041 w (Fin.cons 1 α : Fin (n + 1) → K)) ^ w.mult :=
          Finset.prod_le_prod₀ (fun w _ => pow_nonneg (w126694 _ _) _)
            (fun w _ => pow_le_pow_left₀ (w126694 _ _) (w269590 w α hx) _)
      _ = ((n : ℝ) * w646365 x) ^ Module.finrank ℚ K *
          ∏ w : InfinitePlace K, w467041 w (Fin.cons 1 α : Fin (n + 1) → K) ^ w.mult := by
        rw [Finset.prod_congr rfl fun w _ => mul_pow _ _ _, Finset.prod_mul_distrib,
          Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hfin : (∏ᶠ v : FinitePlace K,
      w369295 v (Fin.cons 1 ![∑ i, α i * (x i : K)] : Fin (1 + 1) → K)) ≤
      ∏ᶠ v : FinitePlace K, w369295 v (Fin.cons 1 α : Fin (n + 1) → K) :=
    finprod_le_finprod₀ (w064246 _) (fun v => w980710 _ _)
      (w064246 _) (fun v => w038133 v α x)
  calc _ ≤ (((n : ℝ) * w646365 x) ^ Module.finrank ℚ K *
          ∏ w : InfinitePlace K, w467041 w (Fin.cons 1 α : Fin (n + 1) → K) ^ w.mult) *
        ∏ᶠ v : FinitePlace K, w369295 v (Fin.cons 1 α : Fin (n + 1) → K) :=
        mul_le_mul w075085 hfin (finprod_nonneg fun v => w980710 _ _)
          (mul_nonneg (pow_nonneg hc _)
            (Finset.prod_nonneg fun w _ => pow_nonneg (w126694 _ _) _))
    _ = _ := by ring

theorem w191234 : w455368 := by
  intro F _ _ n α x hx
  have hd : (0 : ℝ) < Module.finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have hc : (0 : ℝ) < n * w646365 x := zero_lt_one.trans_le (w356461 hx)
  have hA := w159267 (K := F) α
  have hB := w159267 (K := F) ![∑ i, α i * (x i : F)]
  unfold w819823 v818239
  rw [div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  calc Real.log (w126728 (Fin.cons 1 ![∑ i, α i * (x i : F)] : Fin (1 + 1) → F))
      ≤ Real.log (((n : ℝ) * w646365 x) ^ Module.finrank ℚ F *
          w126728 (Fin.cons 1 α : Fin (n + 1) → F)) :=
        Real.log_le_log hB (w861060 α hx)
    _ = Real.log (w126728 (Fin.cons 1 α : Fin (n + 1) → F)) +
          Real.log ((n : ℝ) * w646365 x) * Module.finrank ℚ F := by
        rw [Real.log_mul (pow_ne_zero _ hc.ne') hA.ne', Real.log_pow]
        ring

end w439130.v447140.v804606
