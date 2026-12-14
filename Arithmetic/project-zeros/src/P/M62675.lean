module

public import P.M88766
public import P.M74424
public import P.M44049
public import P.M18200

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace w920300.w716291

open w541013

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w147386 (E : w541013 L) {a₀ : ℝ} (ha : 0 < a₀) {g : (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ}
    {c : w541013.w263970 L} {s : (L ≃ₐ[ℚ] L) → Finset ℝ}
    (hg0 : ∀ σ u, 0 ≤ g σ u) (hgn : ∀ σ u, g σ u ≤ n)
    (hsupp : ∀ σ u, g σ u ≠ 0 →
      E.g.β < a₀ * Real.exp (-u) ∧ a₀ * Real.exp (-u) ≤ E.w368455 (E.w646443 - E.m₁))
    (hs : ∀ σ, (s σ).card ≤ J)
    (w498352 : ∀ σ u u', (∀ v ∈ s σ, v < min u u' ∨ max u u' < v) → g σ u = g σ u')
    (w926297 : ∀ σ j, j < E.w646443 →
      (∀ v ∈ s σ, v < Real.log (a₀ / (E.w368455 j * Real.exp E.w348346)) ∨ Real.log (a₀ / E.w368455 j) < v) →
      ∀ μ ∈ E.w317654 j, g σ (Real.log (a₀ / μ)) = c σ j)
    (Z U : ℝ) :
    a₀ * w793670 E.P E.w196953 Z U g -
        8 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 2 * E.w368455 (E.w646443 - E.m₁) / E.P *
          ((J + 1) * E.w348346 + 1 / ((E.N₁ : ℝ) - 1)) ≤
      E.v167553 c := by
  classical
  have hgB : ∀ σ u, |g σ u| ≤ n := fun σ u => by rw [abs_of_nonneg (hg0 σ u)]; exact hgn σ u
  set R := (Finset.Icc 1 ⌊Z⌋₊).filter (fun k => (E.P : ℝ) ^ k ≤ Z) with hR
  set C : ℝ := (J + 1) * E.w348346 + 1 / ((E.N₁ : ℝ) - 1) with hC
  set w844720 : ℝ := E.w368455 (E.w646443 - E.m₁) with hμt
  set T : ℕ → (L ≃ₐ[ℚ] L) → ℕ → ℝ := fun k τ j =>
    if j + k * E.m₁ < E.w646443 then E.w348346 * E.w368455 j * (c (E.w196953 ^ k * τ) j : ℝ) * c τ (j + k * E.m₁) else 0
    with hT
  have hN1 : (1 : ℝ) ≤ (E.N₁ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.w477225
    linarith
  have w000845 : 0 ≤ E.w348346 := mul_nonneg (by linarith) E.g.w890138.le
  have w819175 : 0 ≤ C := add_nonneg (mul_nonneg (by positivity) w000845) (by positivity)
  have w573497 : 0 ≤ w844720 := (mul_pos E.g.w751549 (Real.exp_pos _)).le
  have w404670 : ∀ k τ j, 0 ≤ T k τ j := by
    intro k τ j
    simp only [hT]
    split_ifs
    · exact mul_nonneg (mul_nonneg (mul_nonneg w000845 (mul_pos E.g.w751549 (Real.exp_pos _)).le)
        (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    · exact le_rfl
  have w460004 : (5 : ℝ) ≤ E.P := by exact_mod_cast E.w982104
  have w586911 : a₀ * w793670 E.P E.w196953 Z U g ≤ ∑ k ∈ R, ∑ τ : L ≃ₐ[ℚ] L,
      ∫ μ in Set.Ioi 0, g τ (Real.log (a₀ / μ) - k * Real.log E.P) * g (E.w196953 ^ k * τ) (Real.log (a₀ / μ)) := by
    unfold w793670
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun τ _ => ?_
    exact w073007 (U := U) ha
      (h := fun u => g τ (u - k * Real.log E.P) * g (E.w196953 ^ k * τ) u)
      (fun u => mul_nonneg (hg0 _ _) (hg0 _ _))
      (w774215 (b := k * Real.log E.P) ha E.g.w751549 (w498352 τ)
        (w498352 (E.w196953 ^ k * τ)) (hgB τ) (hgB _) (hsupp _))
  have w651658 : ∀ k ∈ R, ∀ τ : L ≃ₐ[ℚ] L,
      ∫ μ in Set.Ioi 0, g τ (Real.log (a₀ / μ) - k * Real.log E.P) * g (E.w196953 ^ k * τ) (Real.log (a₀ / μ)) ≤
        ∑ j ∈ Finset.range E.w646443, T k τ j + 4 * (n : ℝ) ^ 2 * w844720 * C * ((E.P : ℝ)⁻¹) ^ k := by
    intro k hk τ
    have w578897 : 1 ≤ k := (Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1).1
    have := w893088 E ha (c := c) hg0 hgn hsupp hs w498352 w926297 w578897 τ
    refine this.trans (le_of_eq ?_)
    rw [← Finset.sum_filter, div_eq_mul_inv, ← inv_pow]
    ring
  have step3 : ∑ k ∈ R, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.w646443, T k τ j ≤ E.v167553 c := by
    have hIdx : E.v167553 c = ∑ k ∈ Finset.Icc 1 E.w646443, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.w646443, T k τ j := by
      unfold v167553
      simp only [Finset.sum_filter]
      calc _ = ∑ τ : L ≃ₐ[ℚ] L, ∑ k ∈ Finset.Icc 1 E.w646443, ∑ j ∈ Finset.range E.w646443, T k τ j :=
            Finset.sum_congr rfl fun τ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hIdx]
    calc ∑ k ∈ R, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.w646443, T k τ j
        ≤ ∑ k ∈ R ∪ Finset.Icc 1 E.w646443, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.w646443, T k τ j :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun k _ _ =>
            Finset.sum_nonneg fun τ _ => Finset.sum_nonneg fun j _ => w404670 k τ j
      _ = ∑ k ∈ Finset.Icc 1 E.w646443, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.w646443, T k τ j := by
          refine (Finset.sum_subset Finset.subset_union_right fun k hk hk' => ?_).symm
          have w578897 : 1 ≤ k := by
            rcases Finset.mem_union.1 hk with hk | hk
            · exact (Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1).1
            · exact (Finset.mem_Icc.1 hk).1
          have w966832 : E.w646443 < k := by
            by_contra hle
            exact hk' (Finset.mem_Icc.2 ⟨w578897, not_lt.1 hle⟩)
          refine Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun j _ => ?_
          simp only [hT]
          have : k ≤ k * E.m₁ := Nat.le_mul_of_pos_right k E.w132638
          rw [if_neg (by omega)]
  have step4 : ∑ k ∈ R, ∑ w354584 : L ≃ₐ[ℚ] L, 4 * (n : ℝ) ^ 2 * w844720 * C * ((E.P : ℝ)⁻¹) ^ k ≤
      8 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 2 * w844720 / E.P * C := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    set r : ℝ := (E.P : ℝ)⁻¹ with hr
    have hr0 : 0 ≤ r := inv_nonneg.2 (by linarith)
    have w578864 : r ≤ 1 / 5 := by rw [hr, one_div]; exact inv_anti₀ (by norm_num) w460004
    have w702938 : ∑ k ∈ R, r ^ k ≤ 2 * r := by
      calc ∑ k ∈ R, r ^ k ≤ ∑ k ∈ Finset.Ico 1 (⌊Z⌋₊ + 1), r ^ k := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => pow_nonneg hr0 k
            intro k hk
            have := Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1
            exact Finset.mem_Ico.2 ⟨this.1, Nat.lt_succ_of_le this.2⟩
        _ ≤ r ^ 1 / (1 - r) := geom_sum_Ico_le_of_lt_one hr0 (by linarith)
        _ ≤ 2 * r := by
            rw [pow_one, div_le_iff₀ (by linarith)]
            nlinarith
    have hK0 : 0 ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (4 * (n : ℝ) ^ 2 * w844720 * C) := by positivity
    rw [← mul_assoc]
    calc (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (4 * (n : ℝ) ^ 2 * w844720 * C) * ∑ k ∈ R, r ^ k
        ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (4 * (n : ℝ) ^ 2 * w844720 * C) * (2 * r) :=
          mul_le_mul_of_nonneg_left w702938 hK0
      _ = 8 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 2 * w844720 / E.P * C := by
          rw [hr, div_eq_mul_inv]
          ring
  have total : a₀ * w793670 E.P E.w196953 Z U g ≤ E.v167553 c +
      8 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 2 * w844720 / E.P * C := by
    refine w586911.trans ?_
    calc ∑ k ∈ R, ∑ τ : L ≃ₐ[ℚ] L, ∫ μ in Set.Ioi 0,
          g τ (Real.log (a₀ / μ) - k * Real.log E.P) * g (E.w196953 ^ k * τ) (Real.log (a₀ / μ))
        ≤ ∑ k ∈ R, ∑ τ : L ≃ₐ[ℚ] L,
            (∑ j ∈ Finset.range E.w646443, T k τ j + 4 * (n : ℝ) ^ 2 * w844720 * C * ((E.P : ℝ)⁻¹) ^ k) :=
          Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun τ _ => w651658 k hk τ
      _ = ∑ k ∈ R, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.w646443, T k τ j +
            ∑ k ∈ R, ∑ w354584 : L ≃ₐ[ℚ] L, 4 * (n : ℝ) ^ 2 * w844720 * C * ((E.P : ℝ)⁻¹) ^ k := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_add_distrib
      _ ≤ _ := add_le_add step3 step4
  linarith [total]

end w920300.w716291
