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
    ∑ u, (if S u ↔ S (u + g) then 0 else 1 : ℝ) =
      2 * #{u | S u} - 2 * (2 ^ k * ∑ ξ, c ξ ^ 2 * w049739 ℝ k ξ g) := by
  obtain ⟨f, hf⟩ : ∃ f : v188849 k → ℝ, ∀ u, f u = if S u then 1 else 0 := ⟨_, fun _ => rfl⟩
  have key u : (if S u ↔ S (u + g) then 0 else 1 : ℝ) =
      f u + f (u + g) - 2 * (f u * f (u + g)) := by
    simp only [hf]; by_cases S u <;> by_cases S (u + g) <;> simp [*] <;> norm_num
  rw [sum_congr rfl fun u _ => key u, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    show ∑ u, f (u + g) = ∑ u, f u from Equiv.sum_comp (Equiv.addRight g) f, ← conv c g]
  simp only [hf, sum_boole]; simp only [hc]; ring

private theorem v523684 (g : Fin D → v188849 k) (hg : ∀ ξ ≠ 0, 2 * ∑ p, w049739 ℝ k ξ (g p) ≤ D)
    (S : v188849 k → Prop) [DecidablePred S] : (D : ℝ) * (#{u | S u} * (2 ^ k - #{u | S u})) ≤
      2 ^ k * ∑ p, ∑ u, if S u ↔ S (u + g p) then (0 : ℝ) else 1 := by
  obtain ⟨c, hc0, hc⟩ := v715385 fun u => if S u then (1 : ℝ) else 0
  have hs0 : c 0 * 2 ^ k = (#{u | S u} : ℝ) := by simpa using hc0
  have hP : (2 : ℝ) ^ k * ∑ ξ, c ξ ^ 2 = #{u | S u} := by
    have h := w523780 S hc 0
    simp [w772122 _ (0 : v188849 k), w849168] at h
    linarith
  have hb : 2 * ∑ p, ∑ ξ, c ξ ^ 2 * w049739 ℝ k ξ (g p) ≤ D * ∑ ξ, c ξ ^ 2 + D * c 0 ^ 2 := by
    rw [sum_comm, mul_sum]
    calc _ ≤ ∑ ξ, (D * c ξ ^ 2 + if ξ = 0 then D * c 0 ^ 2 else 0) := sum_le_sum fun ξ _ => ?_
      _ = _ := by rw [sum_add_distrib, ← mul_sum]; simp
    by_cases h : ξ = 0
    · subst h; simp [w849168]; nlinarith
    · have := mul_le_mul_of_nonneg_left (hg ξ h) (sq_nonneg (c ξ))
      simp only [h, if_false, add_zero, ← mul_sum]; linarith
  rw [sum_congr rfl fun p _ => w523780 S hc (g p), sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← mul_sum]
  linear_combination (2 ^ k : ℝ) ^ 2 * hb + (D * 2 ^ k : ℝ) * hP +
    (D * (#{u | S u} + c 0 * 2 ^ k) : ℝ) * hs0

private theorem w102349 (g : Fin D → v188849 k) (hg : ∀ ξ ≠ 0, 2 * ∑ p, w049739 ℝ k ξ (g p) ≤ D)
    (S : v188849 k → Prop) [DecidablePred S] :
    D * min #{u | S u} #{u | ¬ S u} ≤ 2 * #{p : v188849 k × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))} := by
  have h := v523684 g hg S
  have hN : (2 : ℝ) ^ k = #{u | S u} + #{u | ¬ S u} := by
    norm_cast; rw [card_filter_add_card_filter_not]; simp
  have hC : (#{p : v188849 k × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))} : ℝ) =
      ∑ p, ∑ u, if S u ↔ S (u + g p) then (0 : ℝ) else 1 := by
    rw [← sum_boole, Fintype.sum_prod_type_right]; simp only [ite_not]
  rw [hN, add_sub_cancel_left] at h
  rw [← Nat.cast_le (α := ℝ)]; push_cast; rw [hC]
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 ^ k)
  rw [hN]
  linear_combination 2 * h + (D * #{u | S u} : ℝ) * min_le_right (#{u | S u} : ℝ) #{u | ¬ S u} +
    (D * #{u | ¬ S u} : ℝ) * min_le_left (#{u | S u} : ℝ) #{u | ¬ S u}

theorem w657485 (hD : 0 < D) {g : Fin D → Fin k → w367924}
    (hg : ∀ (S : (Fin k → w367924) → Prop) [DecidablePred S], D * min #{u | S u} #{u | ¬ S u} ≤
      2 * #{p : (Fin k → w367924) × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))})
    (S : (Fin k → w367924) → Prop) (hS : ∀ u p, S u ↔ S (u + g p)) (u v : Fin k → w367924) (hu : S u) :
    S v := by
  classical
  by_contra w573381
  have h := hg S
  have h0 : #{p : (Fin k → w367924) × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))} = 0 := by simpa using hS
  rw [h0] at h
  exact (Nat.mul_pos hD (lt_min (card_pos.2 ⟨u, by simpa⟩) (card_pos.2 ⟨v, by simpa⟩))).not_ge h

theorem w376074 (a : ℕ) :
    ∃ g : Fin (4 ^ a) → Fin (a * a) → w367924, Submodule.span w367924 (Set.range g) = ⊤ ∧
    ∀ (S : (Fin (a * a) → w367924) → Prop) [DecidablePred S],
      4 ^ a * min #{u | S u} #{u | ¬ S u} ≤
        2 * #{p : (Fin (a * a) → w367924) × Fin (4 ^ a) | ¬ (S p.1 ↔ S (p.1 + g p.2))} := by
  obtain ⟨g, hg⟩ := w083519 a le_rfl
  have e := @w102349 _ _ g (by exact_mod_cast hg)
  refine ⟨g, Submodule.eq_top_iff'.2 fun v => ?_, e⟩
  let M := Submodule.span w367924 (Set.range g)
  exact w657485 (by positivity) e (· ∈ M)
    (fun u p => (M.add_mem_iff_left (Submodule.subset_span ⟨p, rfl⟩)).symm) 0 v M.zero_mem

end w357961.v816579.w261637
