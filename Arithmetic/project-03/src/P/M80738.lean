module

public import P.M69931

@[expose] public section

open scoped NNReal BigOperators

namespace w357961.w075803.w152555

variable {n : ℕ} (o : Fin n)

theorem w651089 (t : ℝ≥0) (f : Fin n → ℝ) : ∑ j, (w939442 o t j : ℝ) * f j = t * f o := by
  simp [w939442, apply_ite NNReal.toReal]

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
  split_ifs <;> first | omega | rfl

theorem w791124 (i : ℕ) (j : Fin n) : (w152791 o i j : ℝ) - w939442 o i j = if (j : ℕ) < o then 1 else 0 := by
  simp only [w152791, w939442, Fin.ext_iff, Fin.lt_def]
  split_ifs <;> first | omega | simp

private theorem w745503 (f : ℕ → ℝ) :
    ∑ j : Fin n, (if (j : ℕ) < o then f j else 0) = ∑ j ∈ Finset.range o, f j := by
  rw [Fin.sum_univ_eq_sum_range fun j => if j < (o : ℕ) then f j else 0, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem w788822 (i : ℕ) : ∑ j : Fin n, ∑ j' : Fin n,
    ((w152791 o i j : ℝ) - w939442 o i j) * (w152791 o i j' - w939442 o i j') * (min (j : ℕ) j' + 1) ≤ (o : ℕ) ^ 2 * n / 2 := by
  have inner : ∀ j : Fin n, ∑ j' : Fin n,
      ((w152791 o i j : ℝ) - w939442 o i j) * (w152791 o i j' - w939442 o i j') * (min (j : ℕ) j' + 1) =
      if (j : ℕ) < o then ∑ j' ∈ Finset.range o, ((min (j : ℕ) j' : ℕ) + 1 : ℝ) else 0 := fun j => by
    rw [← w745503]
    simp only [w791124]
    split_ifs <;> simp
  simp only [inner]
  rw [w745503 o fun j => ∑ j' ∈ Finset.range o, ((min j j' : ℕ) + 1 : ℝ), w950668]
  have hn : ((o : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast o.2
  rcases (o : ℕ).eq_zero_or_pos with h | h
  · simp [h]
  · have h1 : (1 : ℝ) ≤ (o : ℕ) := by exact_mod_cast h
    have h₂ : ((o : ℕ) : ℝ) ^ 2 * ((o : ℕ) + 1) ≤ (o : ℕ) ^ 2 * n := by gcongr
    have h₃ : 0 ≤ ((o : ℕ) : ℝ) * ((o : ℕ) + 1) * ((o : ℕ) - 1) := by
      have := sub_nonneg.2 h1
      positivity
    linarith

end w357961.w075803.w152555
