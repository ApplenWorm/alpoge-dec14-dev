module

public import P.M95262
import Q.M15507

@[expose] public section

open Finset

namespace w357961.v816579.w261637

open w552359 v810778

variable {k D : ℕ}

private theorem w523780 (S : v188849 k → Prop) [DecidablePred S] {c : v188849 k → ℝ}
    (hc : ∀ u, (if S u then 1 else 0 : ℝ) = ∑ ξ, c ξ * w049739 ℝ k ξ u) (g : v188849 k) :
    ∑ u, (if S u ↔ S (u + g) then 0 else 1 : ℝ) = 2 * #{u | S u} - 2 * (2 ^ k * ∑ ξ, c ξ ^ 2 * w049739 ℝ k ξ g) := by
  have hshift : ∑ u, (if S (u + g) then 1 else 0 : ℝ) = ∑ u, if S u then 1 else 0 :=
    Equiv.sum_comp (Equiv.addRight g) fun u => if S u then 1 else 0
  rw [← conv c g, ← sum_boole, two_mul (∑ u, _), mul_sum]
  nth_rewrite 2 [← hshift]
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← hc, ← hc]
  by_cases h : S u <;> by_cases h' : S (u + g) <;> simp [h, h']
  norm_num

private theorem v523684 (g : Fin D → v188849 k) (hg : ∀ ξ ≠ 0, 2 * ∑ p, w049739 ℝ k ξ (g p) ≤ D) (S : v188849 k → Prop)
    [DecidablePred S] : (D : ℝ) * (#{u | S u} * (2 ^ k - #{u | S u})) ≤
      2 ^ k * ∑ p, ∑ u, if S u ↔ S (u + g p) then (0 : ℝ) else 1 := by
  obtain ⟨c, c0, hc⟩ := v715385 fun u => if S u then 1 else 0
  rw [sum_boole] at c0
  have w256728 : (#{u | S u} : ℝ) = 2 ^ k * ∑ ξ, c ξ ^ 2 := by
    have := w523780 S hc 0
    simp only [add_zero, ite_true, sum_const_zero, w772122 _ (0 : v188849 k), w849168, mul_one] at this
    linarith
  have w328243 : ∑ ξ, c ξ ^ 2 * (2 * ∑ p, w049739 ℝ k ξ (g p)) ≤ (∑ ξ, c ξ ^ 2) * D + c 0 ^ 2 * D := by
    rw [sum_mul, ← sum_ite_eq_of_mem' univ 0 (fun ξ => c ξ ^ 2 * D) (mem_univ _), ← sum_add_distrib]
    refine sum_le_sum fun ξ _ => ?_
    by_cases q : ξ = 0
    · simp [q, w849168]
      linarith
    · simpa [q] using mul_le_mul_of_nonneg_left (hg ξ q) (sq_nonneg (c ξ))
  simp only [mul_left_comm _ (2 : ℝ), ← mul_sum _ _ (2 : ℝ)] at w328243
  simp only [w523780 S hc, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_comm]
  simp only [← mul_sum]
  have hN : (0 : ℝ) < 2 ^ k := by positivity
  have := mul_le_mul_of_nonneg_left w328243 (mul_pos hN hN).le
  linear_combination this - D * 2 ^ k * w256728 + D * (c 0 * 2 ^ k + #{u | S u}) * c0

private theorem w102349 (g : Fin D → v188849 k) (hg : ∀ ξ ≠ 0, 2 * ∑ p, w049739 ℝ k ξ (g p) ≤ D) (S : v188849 k → Prop)
    [DecidablePred S] :
    D * min #{u | S u} #{u | ¬ S u} ≤ 2 * #{p : v188849 k × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))} := by
  have h := v523684 g hg S
  have w469651 : ∑ p, ∑ u, (if S u ↔ S (u + g p) then (0 : ℝ) else 1) =
      #{p : v188849 k × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))} := by
    rw [← sum_boole, Fintype.sum_prod_type_right]
    simp only [ite_not]
  have w446516 : #{u | S u} + #{u | ¬ S u} = 2 ^ k := by
    rw [card_filter_add_card_filter_not]
    simp
  rw [w469651, show (2 : ℝ) ^ k - #{u | S u} = #{u | ¬ S u} from sub_eq_of_eq_add' (by exact_mod_cast w446516.symm)] at h
  replace h : D * (#{u | S u} * #{u | ¬ S u}) ≤ 2 ^ k * #{p : v188849 k × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))} := by
    exact_mod_cast h
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos k)
  have w159613 : 2 ^ k * min #{u | S u} #{u | ¬ S u} ≤ 2 * (#{u | S u} * #{u | ¬ S u}) := by
    rw [← w446516]
    rcases le_total #{u | S u} #{u | ¬ S u} with q | q
    · rw [min_eq_left q]
      nlinarith
    · rw [min_eq_right q]
      nlinarith
  nlinarith [Nat.mul_le_mul_left D w159613]

theorem w657485 (hD : 0 < D) {g : Fin D → Fin k → w367924}
    (hg : ∀ (S : (Fin k → w367924) → Prop) [DecidablePred S], D * min #{u | S u} #{u | ¬ S u} ≤
      2 * #{p : (Fin k → w367924) × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))})
    (S : (Fin k → w367924) → Prop) (hS : ∀ u p, S u ↔ S (u + g p)) (u v : Fin k → w367924) (hu : S u) : S v := by
  classical
  by_contra w573381
  have h := hg S
  simp only [← hS, not_true, filter_false, card_empty] at h
  have h1 : 0 < #{u | S u} := card_pos.2 ⟨u, by simpa⟩
  have h2 : 0 < #{u | ¬ S u} := card_pos.2 ⟨v, by simpa⟩
  exact absurd h (not_le.2 (Nat.mul_pos hD (lt_min h1 h2)))

theorem w376074 (a : ℕ) : ∃ g : Fin (4 ^ a) → Fin (a * a) → w367924, Submodule.span w367924 (Set.range g) = ⊤ ∧
    ∀ (S : (Fin (a * a) → w367924) → Prop) [DecidablePred S],
      4 ^ a * min #{u | S u} #{u | ¬ S u} ≤
        2 * #{p : (Fin (a * a) → w367924) × Fin (4 ^ a) | ¬ (S p.1 ↔ S (p.1 + g p.2))} := by
  obtain ⟨g, hg⟩ := w083519 (k := a * a) a le_rfl
  have w354342 := fun S [DecidablePred S] => w102349 g (by exact_mod_cast hg) S
  refine ⟨g, eq_top_iff.2 fun v _ => ?_, w354342⟩
  refine w657485 (by positivity) w354342 (· ∈ Submodule.span w367924 (Set.range g)) (fun u p => ?_) 0 v
    (zero_mem _)
  exact (Submodule.add_mem_iff_left _ (Submodule.subset_span (Set.mem_range_self p))).symm

end w357961.v816579.w261637
