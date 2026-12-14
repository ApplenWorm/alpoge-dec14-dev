module
public import P.M14724

public section

namespace w439130.w611278

open Polynomial

private theorem w549746 (ε : ℝ) (hε : 0 ≤ ε) (z : ℂ) (s : Multiset ℂ)
    (hs : ∀ ρ ∈ s, ε ≤ ‖z - ρ‖) :
    ε ^ Multiset.card s ≤ ‖(s.map fun ρ => z - ρ).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, pow_succ']
    exact mul_le_mul (hs a (Multiset.mem_cons_self a s))
      (ih fun ρ hρ => hs ρ (Multiset.mem_cons_of_mem hρ)) (pow_nonneg hε _) (norm_nonneg _)

private theorem w490004 (p : ℂ[X]) (hp : p.Monic) (z : ℂ) :
    p.eval z = (p.roots.map fun ρ => z - ρ).prod := by
  have h := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp
    IsAlgClosed.card_roots_eq_natDegree
  calc p.eval z = ((p.roots.map fun a => X - C a).prod).eval z := by rw [h]
    _ = (p.roots.map fun ρ => z - ρ).prod := by
      rw [eval_multiset_prod, Multiset.map_map]
      simp only [Function.comp_def, eval_sub, eval_X, eval_C]

private theorem w315741 (p : ℂ[X]) (n : ℕ) (hn : p.natDegree ≤ n) (δ : ℝ)
    (hc : ∀ i, ‖p.coeff i‖ ≤ δ) (z : ℂ) :
    ‖p.eval z‖ ≤ δ * ∑ i ∈ Finset.range (n + 1), ‖z‖ ^ i := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hn), Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (hc i) (pow_nonneg (norm_nonneg _) _)

theorem w349018 : w468236 := by
  intro q _ z hz ε hε
  have hS0 : 0 ≤ ∑ i ∈ Finset.range (q.natDegree + 1), ‖z‖ ^ i :=
    Finset.sum_nonneg fun i _ => pow_nonneg (norm_nonneg _) _
  refine ⟨ε ^ q.natDegree / (1 + ∑ i ∈ Finset.range (q.natDegree + 1), ‖z‖ ^ i),
    div_pos (pow_pos hε _) (by linarith), ?_⟩
  intro q' hq' w795580 hc
  by_contra hno
  push Not at hno
  have w965006 : ∀ ρ ∈ q'.roots, ε ≤ ‖z - ρ‖ := by
    intro ρ hρ
    rw [norm_sub_rev]
    exact hno ρ ((mem_roots hq'.ne_zero).1 hρ)
  have w800715 : ε ^ q.natDegree ≤ ‖q'.eval z‖ := by
    rw [w490004 q' hq' z, ← w795580, ← IsAlgClosed.card_roots_eq_natDegree]
    exact w549746 ε hε.le z _ w965006
  have w974735 : ‖q'.eval z‖ ≤ ε ^ q.natDegree /
      (1 + ∑ i ∈ Finset.range (q.natDegree + 1), ‖z‖ ^ i) *
      ∑ i ∈ Finset.range (q.natDegree + 1), ‖z‖ ^ i := by
    have hdiff : q'.eval z = (q' - q).eval z := by rw [eval_sub, hz.eq_zero, sub_zero]
    rw [hdiff]
    refine w315741 _ _ ?_ _ (fun i => ?_) z
    · exact (natDegree_sub_le _ _).trans (by rw [w795580, max_self])
    · rw [coeff_sub]
      exact (hc i).le
  have hlt : ε ^ q.natDegree / (1 + ∑ i ∈ Finset.range (q.natDegree + 1), ‖z‖ ^ i) *
      ∑ i ∈ Finset.range (q.natDegree + 1), ‖z‖ ^ i < ε ^ q.natDegree := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith [pow_pos hε q.natDegree]
  linarith

end w439130.w611278
