module
public import P.M63978

@[expose] public section

namespace ModularForm

open UpperHalfPlane Function.Periodic
open scoped MatrixGroups

private def w491045 (U : ℕ → ℕ → ℤ) (k j : ℕ) : ℤ :=
  (if j = k then 1 else 0) - ∑ i : Fin k, U i k * w491045 U i j
termination_by k
decreasing_by exact i.isLt

private lemma w315678 (U : ℕ → ℕ → ℤ) (c : ℕ → ℂ) {m k : ℕ} (hk : k ≤ m) :
    ∑ j ∈ Finset.range (m + 1), (w491045 U k j : ℂ) * c j =
      c k - ∑ i ∈ Finset.range k, (U i k : ℂ) *
        ∑ j ∈ Finset.range (m + 1), (w491045 U i j : ℂ) * c j := by
  have hmem : k ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
  have w799057 : ∀ j, (w491045 U k j : ℂ) =
      (if j = k then 1 else 0) - ∑ i ∈ Finset.range k, (U i k : ℂ) * w491045 U i j := by
    intro j
    rw [w491045]
    push_cast
    rw [Fin.sum_univ_eq_sum_range (fun i => (U i k : ℂ) * w491045 U i j)]
  simp_rw [w799057, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', hmem, ite_true, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem w518978 (m : ℕ) : ∃ M : ℕ → ℕ → ℤ,
    ∀ (g : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ)) (τ : ℍ), g τ = ∑ i ∈ Finset.range (m + 1),
      (∑ k ∈ Finset.range (m + 1), (M i k : ℂ) * (qExpansion 1 g).coeff k) *
        ModularForm.discriminant τ ^ i * E₄ τ ^ (3 * (m - i)) := by
  classical
  have hB : ∀ i, ∃ B : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ), i ≤ m →
      (∀ τ, B τ = ModularForm.discriminant τ ^ i * E₄ τ ^ (3 * (m - i))) ∧
      (∀ n, ∃ z : ℤ, (qExpansion 1 B).coeff n = z) ∧ (∀ n < i, (qExpansion 1 B).coeff n = 0) ∧
      (qExpansion 1 B).coeff i = 1 := by
    intro i
    by_cases hi : i ≤ m
    · obtain ⟨B, hB⟩ := w196083 hi
      exact ⟨B, fun _ => hB⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose B hB using hB
  have hU : ∀ i k, ∃ z : ℤ, i ≤ m → (qExpansion 1 (B i)).coeff k = z := by
    intro i k
    by_cases hi : i ≤ m
    · obtain ⟨z, hz⟩ := (hB i hi).2.1 k
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose U hU using hU
  have w123368 : ∀ i ≤ m, ∀ k < i, (U i k : ℂ) = 0 := fun i hi k hk => by
    rw [← hU i k hi]
    exact (hB i hi).2.2.1 k hk
  have w039282 : ∀ i ≤ m, (U i i : ℂ) = 1 := fun i hi => by
    rw [← hU i i hi]
    exact (hB i hi).2.2.2
  refine ⟨w491045 U, fun g τ => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℂ, ∀ k, (qExpansion 1 g).coeff k = c k := ⟨_, fun _ => rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℕ → ℂ, ∀ i,
      x i = ∑ k ∈ Finset.range (m + 1), (w491045 U i k : ℂ) * c k := ⟨_, fun _ => rfl⟩
  simp_rw [hc, ← hx]
  have w417285 : ∀ k ≤ m, ∑ i ∈ Finset.range (m + 1), x i * U i k = c k := by
    intro k hk
    rw [← Finset.sum_range_add_sum_Ico _ (show k + 1 ≤ m + 1 by omega)]
    rw [Finset.sum_eq_zero (s := Finset.Ico (k + 1) (m + 1)) (fun i hi => by
      rw [Finset.mem_Ico] at hi
      rw [w123368 i (by omega) k (by omega), mul_zero])]
    rw [add_zero, Finset.sum_range_succ, w039282 k hk, mul_one, hx k,
      w315678 U c hk]
    simp_rw [← hx, mul_comm (U _ k : ℂ)]
    ring
  set D : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ) := g - ∑ i ∈ Finset.range (m + 1), x i • B i with hD
  have hq : ∀ k, (qExpansion 1 D).coeff k =
      c k - ∑ i ∈ Finset.range (m + 1), x i * (qExpansion 1 (B i)).coeff k := by
    intro k
    rw [← qExpansionAddHom_apply one_pos one_mem_strictPeriods_SL, hD, map_sub, map_sum]
    simp only [qExpansionAddHom_apply, map_sub, map_sum, hc]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
      PowerSeries.coeff_smul, smul_eq_mul]
  have hD0 : D = 0 := by
    refine sturm_bound_levelOne_nat ?_
    rw [Nat.mul_div_cancel_left m (by norm_num : 0 < 12)]
    refine lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self m)
      (PowerSeries.nat_le_order _ (m + 1) fun k hk => ?_)
    rw [hq k, ← w417285 k (by omega), sub_eq_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hU i k (by simp at hi; omega)]
  have hτ := congrArg (fun f : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ) => f τ) hD0
  simp only [hD] at hτ
  have hsum : ∀ s : Finset ℕ, (∑ i ∈ s, x i • B i) τ = ∑ i ∈ s, x i * B i τ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [sub_apply, hsum, zero_apply, sub_eq_zero] at hτ
  rw [hτ]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(hB i (by simp at hi; omega)).1 τ, mul_assoc]

end ModularForm
