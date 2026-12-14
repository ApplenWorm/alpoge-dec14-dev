import P.M09355
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w901613.w546555
open MvPolynomial IntermediateField E291425
open w955610 (v343061)
variable {κ : Type} [Field κ]

theorem w469834 (f : v838904 κ 2) (m n : ℕ) (A : w704041 κ 2) : (f.pow (m + n)).pull A = (f.pow m).pull ((f.pow n).pull A) := by
  rw [v838904.v655958, v838904.w603443]
theorem w760146 {ι : Type} [Fintype ι] {m : ℕ} (v : ι → MvPolynomial (Fin 3) κ) (h : ∀ i, (v i).IsHomogeneous m)
    (l : LinearIndependent κ v) : 2 * Fintype.card ι ≤ (m + 1) * (m + 2) := by
  have := w884672 (k := κ) m
  rw [← w007578 (k := κ) m]
  exact Nat.mul_le_mul_left 2 ((finrank_span_eq_card l).symm.trans_le
    (Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 h))))
theorem w946084 {m : ℕ} (H : Fin 4 → w704041 κ 2) (h : ∀ i, (H i).IsHomogeneous m) : ∃ n, ¬ LinearIndependent κ
    (fun α : Fin 3 → Fin (n + 1) => H 0 ^ (3 * n - ∑ i, (α i : ℕ)) * ∏ i, H i.succ ^ (α i : ℕ)) ∧
    ∀ α : Fin 3 → Fin (n + 1), (H 0 ^ (3 * n - ∑ i, (α i : ℕ)) * ∏ i, H i.succ ^ (α i : ℕ)).IsHomogeneous (m * (3 * n)) := by
  have k : ∀ n (α : Fin 3 → Fin (n + 1)), (H 0 ^ (3 * n - ∑ i, (α i : ℕ)) * ∏ i, H i.succ ^ (α i : ℕ)).IsHomogeneous (m * (3 * n)) :=
    fun n α => by
      have := ((h 0).pow (3 * n - ∑ i, (α i : ℕ))).mul (IsHomogeneous.prod Finset.univ _ _ fun i _ => (h i.succ).pow (α i))
      rwa [← Finset.mul_sum, ← mul_add, Nat.sub_add_cancel (by rw [Fin.sum_univ_three]; omega)] at this
  obtain ⟨n, hn⟩ : ∃ n, 9 * m * m + 9 * m + 1 = n := ⟨_, rfl⟩
  refine ⟨n, fun l => ?_, k n⟩
  have c := w760146 _ (k n) l
  simp only [Fintype.card_fun, Fintype.card_fin] at c
  have : n * n * n = n * n * (9 * m * m + 9 * m + 1) := by rw [hn]
  linarith only [c, this, Nat.zero_le (n * n), Nat.zero_le (n * n * n), Nat.mul_le_mul_left m (Nat.le_mul_self n), show 0 < n by omega]
theorem w520682 {ι V : Type} [Fintype ι] [AddCommGroup V] [Module κ V] {v : ι → V} (h : ¬ LinearIndependent κ v) :
    ∃ (r : ℕ) (e : Fin (r + 1) ↪ ι) (c : Fin (r + 1) → κˣ), ∑ i, c i • v (e i) = 0 ∧
      LinearIndependent κ fun i : Fin r => c i.succ • v (e i.succ) := by
  classical
  have ex : ∃ r, ∃ e : Fin r ↪ ι, ¬ LinearIndependent κ (v ∘ e) :=
    ⟨_, (Fintype.equivFin ι).symm.toEmbedding, mt (linearIndependent_equiv _).1 h⟩
  obtain ⟨e, he⟩ := Nat.find_spec ex
  have w544947 := fun r (l : r < Nat.find ex) => not_exists.1 (Nat.find_min ex l)
  generalize Nat.find ex = r at e he w544947
  rcases r with _ | r
  · exact absurd linearIndependent_empty_type he
  have k := fun i : Fin (r + 1) => not_not.1 (w544947 r r.lt_succ_self (i.succAboveEmb.trans e))
  obtain ⟨c, c1, j, c2⟩ := Fintype.not_linearIndependent_iff.1 he
  have c0 : ∀ i, c i ≠ 0 := fun i z => by
    rw [Fin.sum_univ_succAbove _ i, z, zero_smul, zero_add] at c1
    exact c2 (i.succAboveCases (α := fun j => c j = 0) z (Fintype.linearIndependent_iff.1 (k i) _ c1) j)
  exact ⟨r, e, fun i => .mk0 _ (c0 i), c1, (k 0).units_smul fun i => .mk0 _ (c0 i.succ)⟩

end w901613.w546555
