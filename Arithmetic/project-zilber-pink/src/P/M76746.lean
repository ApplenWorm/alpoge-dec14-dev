import P.M00167

namespace w595962

open w242173.K Matrix Complex

variable {g : ℕ} {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ}

theorem w678077 (h : Y.IsSymm) (h0 : Y 0 0 ≠ 0) (x : Fin (g + 1) → ℝ) :
    x ⬝ᵥ Y *ᵥ x = Y 0 0 * (x 0 + ∑ i : Fin g, Y 0 i.succ / Y 0 0 * x i.succ) ^ 2 +
      Fin.tail x ⬝ᵥ w281524 Y *ᵥ Fin.tail x := by
  have hs : ∀ i : Fin g, Y i.succ 0 = Y 0 i.succ := fun i => h.apply 0 i.succ
  have e : Fin.tail x ⬝ᵥ w281524 Y *ᵥ Fin.tail x =
      ∑ i : Fin g, x i.succ * ∑ j : Fin g, Y i.succ j.succ * x j.succ -
        (∑ i : Fin g, Y 0 i.succ * x i.succ) ^ 2 / Y 0 0 := by
    rw [sq, Finset.sum_mul_sum]
    simp only [dotProduct, mulVec, w281524, of_apply, Fin.tail, Finset.sum_div, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have c : ∑ i : Fin g, Y 0 i.succ / Y 0 0 * x i.succ = (∑ i : Fin g, Y 0 i.succ * x i.succ) / Y 0 0 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  have d : ∑ i : Fin g, x i.succ * (Y 0 i.succ * x 0) = x 0 * ∑ i : Fin g, Y 0 i.succ * x i.succ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, c]
  simp only [dotProduct, mulVec, Fin.sum_univ_succ, hs, mul_add, Finset.sum_add_distrib]
  rw [d]
  field_simp
  ring

theorem w641389 (h : Y.PosDef) : (w281524 Y).PosDef := by
  have hY : Y.IsSymm := by simpa using h.isHermitian
  have h0 : 0 < Y 0 0 := h.diag_pos
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    simp only [conjTranspose_apply, star_trivial, w281524, of_apply, hY.apply i.succ j.succ]
    ring
  · let y : Fin (g + 1) → ℝ := Fin.cons (-∑ i : Fin g, Y 0 i.succ / Y 0 0 * x i) x
    have hy : y ≠ 0 := fun e => hx (funext fun i => by simpa [y] using congrFun e i.succ)
    have p := h.dotProduct_mulVec_pos hy
    rw [star_trivial, w678077 hY h0.ne'] at p
    simpa [y] using p

theorem w938826.w017147 (h : Y.IsSymm) (h0 : 0 < Y 0 0) (least : ∀ i, Y 0 0 ≤ Y i i)
    (size : ∀ i : Fin g, |Y 0 i.succ| ≤ Y 0 0 / 2) (k : w938826 (w281524 Y)) : w938826 Y := by
  have hz : ∀ i j : Fin g, Y i.succ j.succ = w281524 Y i j + Y 0 i.succ * Y 0 j.succ / Y 0 0 :=
    fun i j => by simp [w281524]
  have hq : ∀ i j : Fin g, |Y 0 i.succ * Y 0 j.succ / Y 0 0| ≤ Y 0 0 / 4 := fun i j => by
    rw [abs_div, abs_mul, abs_of_pos h0, div_le_iff₀ h0]
    have := mul_le_mul (size i) (size j) (abs_nonneg _) (by positivity)
    linarith
  have lo : ∀ i : Fin g, 3 * Y i.succ i.succ ≤ 4 * w281524 Y i i := fun i => by
    have := le_of_abs_le (hq i i)
    have := hz i i
    have := least i.succ
    linarith
  have up : ∀ i : Fin g, w281524 Y i i ≤ Y i.succ i.succ := fun i => by
    have : 0 ≤ Y 0 i.succ * Y 0 i.succ / Y 0 0 := div_nonneg (mul_self_nonneg _) h0.le
    have := hz i i
    linarith
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  refine ⟨fun i j => ?_, fun x => ?_⟩
  · have hj := least j
    have w163131 : 0 ≤ g * Y j j := mul_nonneg hg (h0.le.trans hj)
    push_cast
    refine Fin.cases ?_ (fun j => ?_) j hj w163131 <;> refine Fin.cases ?_ (fun i => ?_) i <;> intro hj w163131
    · rw [abs_of_pos h0]
      linarith
    · rw [h.apply 0 i.succ]
      linarith [size i]
    · linarith [size j]
    · have := mul_le_mul_of_nonneg_left (up j) hg
      rw [hz i j]
      linarith [abs_add_le (w281524 Y i j) (Y 0 i.succ * Y 0 j.succ / Y 0 0), k.size i j, hq i j]
  · have form := k.form (Fin.tail x)
    rw [w678077 h h0.ne', Fin.sum_univ_succ]
    change ∑ i : Fin g, w281524 Y i i * x i.succ ^ 2 ≤ _ at form
    set c := ∑ i : Fin g, Y 0 i.succ / Y 0 0 * x i.succ with hc
    set s := ∑ i : Fin g, w281524 Y i i * x i.succ ^ 2 with hs
    set d := ∑ i : Fin g, Y i.succ i.succ * x i.succ ^ 2 with hd
    have a1 : 3 * d ≤ 4 * s := by
      rw [hd, hs, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by nlinarith [lo i, sq_nonneg (x i.succ)]
    have a2 : Y 0 0 * ∑ i : Fin g, x i.succ ^ 2 ≤ d := by
      rw [hd, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (least _) (sq_nonneg _)
    have a3 : c ^ 2 ≤ g / 4 * ∑ i : Fin g, x i.succ ^ 2 := by
      refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have b : ∀ i : Fin g, (Y 0 i.succ / Y 0 0) ^ 2 ≤ 1 / 4 := fun i => by
        rw [div_pow, div_le_iff₀ (by positivity), ← sq_abs]
        nlinarith [size i, abs_nonneg (Y 0 i.succ)]
      refine (Finset.sum_le_sum fun i _ => b i).trans (le_of_eq ?_)
      simp [div_eq_mul_inv]
    have w560602 : Y 0 0 * c ^ 2 ≤ g / 4 * d := by
      have := mul_le_mul_of_nonneg_left a3 h0.le
      have := mul_le_mul_of_nonneg_left a2 (by positivity : (0 : ℝ) ≤ g / 4)
      linarith
    have d0 : 0 ≤ d := le_trans (by positivity) a2
    have w531508 : g * (3 * d) ≤ g * (4 * s) := mul_le_mul_of_nonneg_left a1 hg
    have w142267 : 0 ≤ g * s := mul_nonneg hg (by linarith)
    have a7 := mul_le_mul_of_nonneg_left form (by positivity : (0 : ℝ) ≤ g + 2)
    have w955566 : (2 : ℝ) ≤ (g + 1 + 1).factorial := by
      exact_mod_cast le_trans (by omega) (Nat.self_le_factorial (g + 1 + 1))
    have w595379 := mul_le_mul_of_nonneg_right w955566 (by positivity : 0 ≤ Y 0 0 * (x 0 + c) ^ 2)
    have w277002 : Y 0 0 * x 0 ^ 2 ≤ 2 * (Y 0 0 * (x 0 + c) ^ 2) + 2 * (Y 0 0 * c ^ 2) := by
      nlinarith [mul_nonneg h0.le (sq_nonneg (x 0 + 2 * c))]
    have w747348 : (((g + 1 + 1).factorial : ℕ) : ℝ) = (g + 2) * (g + 1).factorial := by
      rw [Nat.factorial_succ (g + 1)]
      push_cast
      ring
    rw [mul_add]
    nth_rewrite 2 [w747348]
    linarith

end w595962
