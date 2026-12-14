module
public import Q.M94296

@[expose] public section

namespace w548559
namespace w711835

theorem w780040 {δ W s M N : ℕ} (hδ : 0 < δ) (hW : 0 < W) (hs : 0 < s) (hN : N ≤ M * s)
    (w633439 : δ * W ≤ 2 * N) :
    0 < ∑ i ∈ Finset.range δ, (s - i * W) ∧
      δ * N ≤ 8 * (M + 1) ^ 2 * ∑ i ∈ Finset.range δ, (s - i * W) := by
  set S := ∑ i ∈ Finset.range δ, (s - i * W) with hS
  constructor
  · have := Finset.single_le_sum (f := fun i => s - i * W) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hδ)
    simp only [zero_mul, Nat.sub_zero] at this
    omega
  set κ := min δ (s / (2 * W) + 1) with w493070
  have w781590 : κ ≤ δ := min_le_left _ _
  have hκ : κ * s ≤ 2 * S := by
    have h1 : ∑ i ∈ Finset.range κ, (s - i * W) ≤ S :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono w781590) (fun _ _ _ => Nat.zero_le _)
    have h2 : ∑ i ∈ Finset.range κ, s ≤ ∑ i ∈ Finset.range κ, 2 * (s - i * W) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [Finset.mem_range] at hi
      have hi' : i ≤ s / (2 * W) := by
        have := min_le_right δ (s / (2 * W) + 1); omega
      have h3 : i * (2 * W) ≤ s := le_trans (Nat.mul_le_mul_right _ hi') (Nat.div_mul_le_self _ _)
      have h4 : 2 * (i * W) ≤ s := by nlinarith
      omega
    rw [← Finset.mul_sum] at h2
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h2
    omega
  have hM : M * (2 * S) ≤ 8 * (M + 1) ^ 2 * S := by
    have : 2 * M ≤ 8 * (M + 1) ^ 2 := by nlinarith
    calc M * (2 * S) = (2 * M) * S := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ this
  rcases Nat.lt_or_ge (s / (2 * W) + 1) δ with hlt | w112245
  · have w347896 : κ = s / (2 * W) + 1 := by omega
    have w954428 : s < κ * (2 * W) := by
      rw [w347896, Nat.add_mul, one_mul]; exact Nat.lt_div_mul_add (by omega)
    have h5 : δ * W ≤ (4 * M * κ) * W := by
      have : 2 * N ≤ 2 * (M * s) := by omega
      have w911673 : M * s ≤ M * (κ * (2 * W)) := Nat.mul_le_mul_left _ w954428.le
      nlinarith
    have h7 : δ ≤ 4 * M * κ := Nat.le_of_mul_le_mul_right h5 hW
    calc δ * N ≤ (4 * M * κ) * (M * s) :=     Nat.mul_le_mul h7 hN
      _ = 4 * M * M * (κ * s) := by ring
      _ ≤ 4 * M * M * (2 * S) := Nat.mul_le_mul_left _ hκ
      _ = (8 * M * M) * S := by ring
      _ ≤ 8 * (M + 1) ^ 2 * S := Nat.mul_le_mul_right _ (by nlinarith)
  · have w347896 : κ = δ := by omega
    rw [w347896] at hκ
    calc δ * N ≤ δ * (M * s)    := Nat.mul_le_mul_left _ hN
      _ = M * (δ * s) := by     ring
      _ ≤ M * (2 * S) := Nat.mul_le_mul_left _ hκ
      _ ≤ 8 * (M + 1) ^ 2 *     S := hM

end w711835
end w548559
