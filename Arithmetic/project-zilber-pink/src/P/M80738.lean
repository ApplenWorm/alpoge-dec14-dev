module

public import P.M69931

@[expose] public section

open scoped NNReal BigOperators

namespace w357961.w075803.w152555

variable {n : ℕ} (o : Fin n)

theorem w651089 (t : ℝ≥0) (f : Fin n → ℝ) : ∑ j, (w939442 o t j : ℝ) * f j = t * f o := by
  rw [Finset.sum_eq_single o (fun j _ hj => by simp [w939442, hj]) (by simp)]
  simp [w939442]

theorem w892326 (t : ℝ≥0) (l : ℕ) : w499190 (w939442 o t) l = if l ≤ (o : ℕ) then t else 0 := by
  rw [w499190, Finset.sum_eq_single o (fun j _ hj => by simp [w939442, hj]) (by simp)]
  simp [w939442]

theorem w452577 (i : ℕ) : w152791 o (i + 1) = w152791 o i + w939442 o 1 := by
  funext j
  simp only [w152791, w939442, Pi.add_apply]
  split_ifs <;> simp

theorem w159583 (i : ℕ) {l : ℕ} (h : (o : ℕ) < l) : w499190 (w152791 o i) l = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [w152791, Fin.ext_iff, Fin.lt_def]
  split_ifs <;> first | rfl | omega

theorem w791124 (i : ℕ) (j : Fin n) :
    (w152791 o i j : ℝ) - w939442 o i j = if (j : ℕ) < o then 1 else 0 := by
  by_cases hj : j = o
  · subst hj; simp [w152791, w939442]
  · simp only [w152791, w939442, hj, ite_false, Fin.lt_def]
    split_ifs <;> simp

private theorem w745503 (f : ℕ → ℝ) :
    ∑ j : Fin n, (if (j : ℕ) < o then f j else 0) = ∑ j ∈ Finset.range o, f j := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < (o : ℕ) then f j else 0) n, ← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  have := o.isLt
  omega

theorem w788822 (i : ℕ) : ∑ j : Fin n, ∑ j' : Fin n,
    ((w152791 o i j : ℝ) - w939442 o i j) * (w152791 o i j' - w939442 o i j') * (min (j : ℕ) j' + 1)
      ≤ (o : ℕ) ^ 2 * n / 2 := by
  have hT : ∀ m : ℕ, ∑ j ∈ Finset.range m, ((j : ℝ) + 1) = m * (m + 1) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have h : ((o : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast o.isLt
  calc _ ≤ ∑ j : Fin n, ∑ j' : Fin n,
        (if (j : ℕ) < o then 1 else 0) * (if (j' : ℕ) < o then (j' : ℝ) + 1 else 0) := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' _ => ?_
        rw [w791124, w791124]
        split_ifs <;> norm_num
    _ ≤ (o : ℕ) ^ 2 * n / 2 := by
        rw [← Finset.sum_mul_sum, w745503 o fun _ => 1, w745503 o fun j => (j : ℝ) + 1, hT]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        nlinarith [mul_nonneg (sq_nonneg ((o : ℕ) : ℝ)) (sub_nonneg.2 h)]

end w357961.w075803.w152555
