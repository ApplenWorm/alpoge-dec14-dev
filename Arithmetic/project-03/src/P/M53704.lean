module
public import P.M07400

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module
open scoped Polynomial.Bivariate

namespace w439130.w250134

private theorem w806291 {ι : Type*} [Fintype ι] (z : ι → ℂ) {M δ : ℝ}
    (w646646 : 0 ≤ M) (hM : ∀ a, ‖z a‖ ≤ M)
    (hp : ∀ j, j < Fintype.card ι → ‖∑ a, z a ^ (j + 1)‖ ≤ δ * M ^ j) {j : ℕ} (hj1 : 1 ≤ j)
    (hjn : j ≤ Fintype.card ι) :
    ‖(∏ a, (X - C (z a))).coeff (Fintype.card ι - j)‖ ≤
      2 ^ Fintype.card ι * δ * M ^ (j - 1) := by
  set n := Fintype.card ι
  set P : ℂ[X] := ∏ a, (X - C (z a))
  have h := w794107 z hjn
  have key : (j : ℝ) * ‖P.coeff (n - j)‖ ≤ j * (2 ^ n * δ * M ^ (j - 1)) := by
    calc (j : ℝ) * ‖P.coeff (n - j)‖ = ‖-(j : ℂ) * P.coeff (n - j)‖ := by
          rw [norm_mul, norm_neg, Complex.norm_natCast]
      _ = ‖∑ i ∈ Finset.range j, P.coeff (n - i) * ∑ a, z a ^ (j - i)‖ := by rw [h]
      _ ≤ ∑ i ∈ Finset.range j, ‖P.coeff (n - i)‖ * ‖∑ a, z a ^ (j - i)‖ :=
          (norm_sum_le _ _).trans (by simp only [norm_mul, le_refl])
      _ ≤ ∑ i ∈ Finset.range j, (2 ^ n * M ^ i) * (δ * M ^ (j - i - 1)) := by
          apply Finset.sum_le_sum
          intro i hi
          rw [Finset.mem_range] at hi
          have h1 := w365340 z w646646 hM (n - i)
          rw [Nat.sub_sub_self (by omega)] at h1
          have h2 := hp (j - i - 1) (by omega)
          rw [show j - i - 1 + 1 = j - i by omega] at h2
          exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = ∑ i ∈ Finset.range j, 2 ^ n * δ * M ^ (j - 1) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mem_range] at hi
          rw [show j - 1 = i + (j - i - 1) by omega, pow_add]
          ring
      _ = j * (2 ^ n * δ * M ^ (j - 1)) := by simp
  exact le_of_mul_le_mul_left key (by exact_mod_cast hj1)

theorem w609191 {ι : Type*} [Fintype ι] (z : ι → ℂ) (a₀ : ι) (hM : ∀ a, ‖z a‖ ≤ ‖z a₀‖) {δ : ℝ}
    (hp : ∀ j, j < Fintype.card ι → ‖∑ a, z a ^ (j + 1)‖ ≤ δ * ‖z a₀‖ ^ j) :
    ‖z a₀‖ ≤ (Fintype.card ι : ℝ) ^ 2 * 2 ^ Fintype.card ι * δ := by
  have hn : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨a₀⟩
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (by simpa using hp 0 hn)
  set n := Fintype.card ι
  set M := ‖z a₀‖ with w357003
  set P : ℂ[X] := ∏ a, (X - C (z a)) with hP
  rcases (show 0 ≤ M from norm_nonneg _).eq_or_lt with h0 | hpos
  · rw [← h0]
    positivity
  have w795580 : P.natDegree = n := by
    rw [hP, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ]
  have w295639 : P.Monic := monic_prod_of_monic _ _ (fun a _ => monic_X_sub_C (z a))
  have hc : P.coeff n = 1 := by
    rw [← w795580]
    exact w295639.coeff_natDegree
  have w000881 : P.eval (z a₀) = 0 := by
    rw [hP, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ a₀) (by simp)
  rw [eval_eq_sum_range, w795580, Finset.sum_range_succ, hc, one_mul] at w000881
  have w815141 : z a₀ ^ n = -∑ k ∈ Finset.range n, P.coeff k * z a₀ ^ k := by
    linear_combination w000881
  have bound : M ^ n ≤ n * (2 ^ n * δ * M ^ (n - 1)) := by
    calc M ^ n = ‖z a₀ ^ n‖ := by rw [norm_pow]
      _ = ‖∑ k ∈ Finset.range n, P.coeff k * z a₀ ^ k‖ := by rw [w815141, norm_neg]
      _ ≤ ∑ k ∈ Finset.range n, ‖P.coeff k‖ * M ^ k :=
          (norm_sum_le _ _).trans (by simp only [norm_mul, norm_pow, M, le_refl])
      _ ≤ ∑ k ∈ Finset.range n, 2 ^ n * δ * M ^ (n - 1) := by
          apply Finset.sum_le_sum
          intro k hk
          rw [Finset.mem_range] at hk
          have h1 := w806291 z hpos.le hM hp (j := n - k) (by omega) (by omega)
          rw [Nat.sub_sub_self hk.le] at h1
          calc ‖P.coeff k‖ * M ^ k ≤ 2 ^ n * δ * M ^ (n - k - 1) * M ^ k :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = 2 ^ n * δ * M ^ (n - 1) := by
                rw [mul_assoc, ← pow_add, show n - k - 1 + k = n - 1 by omega]
      _ = n * (2 ^ n * δ * M ^ (n - 1)) := by simp
  have hM' : M ≤ n * 2 ^ n * δ := by
    have h2 : M * M ^ (n - 1) ≤ (n * 2 ^ n * δ) * M ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
      linarith
    exact le_of_mul_le_mul_right h2 (pow_pos hpos _)
  calc M ≤ n * 2 ^ n * δ := hM'
    _ ≤ (n : ℝ) ^ 2 * 2 ^ n * δ := by
        gcongr
        exact_mod_cast Nat.le_self_pow two_ne_zero n

theorem w464305 {ι : Type*} [Fintype ι] (z : ι → ℂ) {A : ℝ}
    (hp : ∀ j, j < Fintype.card ι → ‖∑ a, z a ^ (j + 1)‖ ≤ A) (a : ι) :
    ‖z a‖ ≤ max 1 ((Fintype.card ι : ℝ) ^ 2 * 2 ^ Fintype.card ι * A) := by
  have : Nonempty ι := ⟨a⟩
  obtain ⟨a₀, ha₀⟩ := Finite.exists_max (fun b => ‖z b‖)
  refine (ha₀ a).trans ?_
  rcases le_or_gt ‖z a₀‖ 1 with h1 | h1
  · exact h1.trans (le_max_left _ _)
  have hn : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨a⟩
  have hA : 0 ≤ A := (norm_nonneg _).trans (by simpa using hp 0 hn)
  refine (w609191 z a₀ ha₀ fun j hj => ?_).trans (le_max_right _ _)
  exact (hp j hj).trans (le_mul_of_one_le_right hA (one_le_pow₀ h1.le))

end w439130.w250134
