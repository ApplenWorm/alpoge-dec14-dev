module

public import P.M78906
public import P.M33881
public import P.M45704
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace w920300.v850939

open Real

theorem w368757 (P : w189047) {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (i₀ : ℤ) :
    w189047.w321324 (fun j k => P j (k - i₀)) h η = w189047.w321324 P (h * Real.exp (i₀ * η)) η := by
  funext j μ
  unfold w189047.w321324
  split_ifs with hμ
  · congr 1
    have w463900 : Real.log (μ / (h * Real.exp (i₀ * η))) = Real.log (μ / h) - i₀ * η := by
      rw [← div_div, Real.log_div (div_pos hμ hh).ne' (Real.exp_pos _).ne', Real.log_exp]
    rw [w463900, sub_div, mul_div_cancel_right₀ _ hη.ne', Int.ceil_sub_intCast]
    ring
  · rfl

theorem w513242 (P : w189047) (η : ℝ) (m : ℕ) (k₀ k₁ i₀ : ℤ) :
    w189047.wt (fun j k => P j (k - i₀)) η m (k₀ + i₀) (k₁ + i₀) =
      Real.exp (i₀ * η) * w189047.wt P η m k₀ k₁ := by
  unfold w189047.wt
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.map_add_right_Ico, Finset.sum_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [addRightEmbedding_apply, add_sub_cancel_right]
  push_cast
  rw [show ((k : ℝ) + i₀ + 1) * η = i₀ * η + (k + 1) * η by ring,
    show ((k : ℝ) + i₀) * η = i₀ * η + k * η by ring, Real.exp_add, Real.exp_add]
  ring

theorem w023050 (P : w189047) (η : ℝ) (m : ℕ) {k₀ k₁ k₀' k₁' : ℤ}
    (h : ∀ j k, P j k ≠ 0 → (k₀ ≤ k ∧ k < k₁) ∧ (k₀' ≤ k ∧ k < k₁')) :
    w189047.wt P η m k₀ k₁ = w189047.wt P η m k₀' k₁' := by
  unfold w189047.wt
  refine Finset.sum_congr rfl fun j _ => ?_
  have hz : ∀ k, (P j k : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) ≠ 0 →
      k ∈ Finset.Ico k₀ k₁ ∩ Finset.Ico k₀' k₁' := by
    intro k hk
    have hP : P j k ≠ 0 := by
      rintro h0
      apply hk
      simp [h0]
    obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := h j k hP
    simp [Finset.mem_inter, Finset.mem_Ico, a, b, c, d]
  have e₁ : ∑ k ∈ Finset.Ico k₀ k₁, (P j k : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) =
      ∑ k ∈ Finset.Ico k₀ k₁ ∩ Finset.Ico k₀' k₁',
        (P j k : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) :=
    (Finset.sum_subset Finset.inter_subset_left fun k _ hk' =>
      by_contra fun h' => hk' (hz k h')).symm
  have e₂ : ∑ k ∈ Finset.Ico k₀' k₁', (P j k : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) =
      ∑ k ∈ Finset.Ico k₀ k₁ ∩ Finset.Ico k₀' k₁',
        (P j k : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) :=
    (Finset.sum_subset Finset.inter_subset_right fun k _ hk' =>
      by_contra fun h' => hk' (hz k h')).symm
  rw [e₁, e₂]

theorem w370397 (K s w162143 : ℕ) (g : ℤ → ℕ) (hg : ∀ k, g k ≠ 0 → 0 ≤ k ∧ k < w162143)
    (hs : s + w162143 ≤ K) :
    w556788 K s (fun j => g ((w162143 : ℤ) - 1 - j)) =
      fun i => g (i - ((K : ℤ) - s - w162143)) := by
  funext i
  unfold w556788
  by_cases hi : 0 ≤ i ∧ i + s + 1 ≤ K
  · rw [if_pos hi]
    beta_reduce
    congr 1
    omega
  · rw [if_neg hi]
    by_contra w713276
    have := hg _ fun h0 => w713276 h0.symm
    omega

theorem w685391 {x η : ℝ} (hx : 0 < x) (hη : 0 < η) {K s m : ℕ} (hK : (K : ℝ) * η = Real.log x)
    {ψ : ℕ → ℕ} (hψ : ∀ j, ψ j ≤ m) (hsupp : ∀ j, ψ j ≠ 0 → s + j + 1 ≤ K) :
    w189047.wt (w189047.w225257 (w556788 K s ψ)) η m 0 K =
      x * ∫ u in (0 : ℝ)..Real.log x, w697876 η (fun j => (ψ j : ℝ)) s u * Real.exp (-u) := by
  have heq : ∀ n : ℕ, Set.EqOn (fun u => w697876 η (fun j => (ψ j : ℝ)) s u * Real.exp (-u))
      (fun u => (if s ≤ n then (ψ (n - s) : ℝ) else 0) * Real.exp (-u))
      (Set.Ioo ((n : ℝ) * η) (((n + 1 : ℕ) : ℝ) * η)) := by
    intro n u hu
    simp only [Set.mem_Ioo] at hu
    push_cast at hu
    simp only [w697876]
    by_cases hsn : s ≤ n
    · have hsn' : (s : ℝ) ≤ n := by exact_mod_cast hsn
      have h1 : (s : ℝ) * η ≤ u := by
        have := mul_le_mul_of_nonneg_right hsn' hη.le
        linarith [hu.1]
      rw [if_pos h1, if_pos hsn]
      have hfl : ⌊(u - s * η) / η⌋₊ = n - s := by
        rw [Nat.floor_eq_iff (div_nonneg (by linarith) hη.le), Nat.cast_sub hsn, le_div_iff₀ hη,
          div_lt_iff₀ hη]
        constructor <;> linarith [hu.1, hu.2]
      rw [hfl]
    · have hns : ((n : ℝ) + 1) ≤ s := by exact_mod_cast (by omega : n + 1 ≤ s)
      have h1 : ¬ (s : ℝ) * η ≤ u := by
        have := mul_le_mul_of_nonneg_right hns hη.le
        intro h'
        linarith [hu.2]
      rw [if_neg h1, if_neg hsn]
  have hlt : ∀ n : ℕ, (n : ℝ) * η < ((n + 1 : ℕ) : ℝ) * η := fun n => by
    push_cast
    linarith
  have hI : ∀ a b c : ℝ, ∫ u in a..b, c * Real.exp (-u) = c * (Real.exp (-a) - Real.exp (-b)) := by
    intro a b c
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_neg (fun u => Real.exp u),
      integral_exp]
  have w730263 : ∀ n : ℕ, ∫ u in (n : ℝ) * η..((n + 1 : ℕ) : ℝ) * η,
      w697876 η (fun j => (ψ j : ℝ)) s u * Real.exp (-u) =
        (if s ≤ n then (ψ (n - s) : ℝ) else 0) *
          (Real.exp (-((n : ℝ) * η)) - Real.exp (-(((n + 1 : ℕ) : ℝ) * η))) := by
    intro n
    rw [intervalIntegral.integral_of_le (hlt n).le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (heq n),
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hlt n).le, hI]
  have hint : ∀ n < K, IntervalIntegrable (fun u => w697876 η (fun j => (ψ j : ℝ)) s u * Real.exp (-u))
      MeasureTheory.volume ((n : ℝ) * η) (((n + 1 : ℕ) : ℝ) * η) := by
    intro n _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hlt n).le,
      integrableOn_Ioc_iff_integrableOn_Ioo]
    refine MeasureTheory.IntegrableOn.congr_fun ?_ (heq n).symm measurableSet_Ioo
    exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioo_subset_Icc_self
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := fun n : ℕ => (n : ℝ) * η) hint
  simp only [Nat.cast_zero, zero_mul] at hsum
  have w725415 : ∀ k : ℤ, ∑ j ∈ Finset.range m, ((w189047.w225257 (w556788 K s ψ) j k : NNReal) : ℝ) =
      (w556788 K s ψ k : ℝ) := by
    intro k
    have hle : w556788 K s ψ k ≤ m := by
      unfold w556788
      split_ifs
      · exact hψ _
      · exact Nat.zero_le _
    have w220495 : ∀ j ∈ Finset.range m, ((w189047.w225257 (w556788 K s ψ) j k : NNReal) : ℝ) =
        if j ∈ Finset.range (w556788 K s ψ k) then 1 else 0 := by
      intro j _
      unfold w189047.w225257
      by_cases hj : j < w556788 K s ψ k
      · simp [hj]
      · simp [hj]
    rw [Finset.sum_congr rfl w220495, Finset.sum_ite_mem,
      Finset.inter_eq_right.mpr (Finset.range_mono hle)]
    simp
  have hx' : x = Real.exp (K * η) := by rw [hK, Real.exp_log hx]
  unfold w189047.wt
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, w725415]
  rw [← hK, ← hsum, Finset.sum_congr rfl fun n _ => w730263 n, Finset.mul_sum]
  refine Finset.sum_nbij' (fun k : ℤ => ((K : ℤ) - 1 - k).toNat) (fun n : ℕ => (K : ℤ) - 1 - n)
    ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.coe_Ico, Set.mem_Ico, Finset.mem_coe, Finset.mem_Ico] at hk
    simp only [Finset.mem_coe, Finset.mem_range]
    omega
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_range] at hn
    simp only [Finset.mem_coe, Finset.mem_Ico]
    omega
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_Ico] at hk
    omega
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_range] at hn
    omega
  · intro k hk
    simp only [Finset.mem_Ico] at hk
    beta_reduce
    have hnk : ((((K : ℤ) - 1 - k).toNat : ℕ) : ℤ) = K - 1 - k := Int.toNat_of_nonneg (by omega)
    have hnr : ((((K : ℤ) - 1 - k).toNat : ℕ) : ℝ) = K - 1 - k := by exact_mod_cast hnk
    have hc : (w556788 K s ψ k : ℝ) = if s ≤ ((K : ℤ) - 1 - k).toNat then
        (ψ (((K : ℤ) - 1 - k).toNat - s) : ℝ) else 0 := by
      unfold w556788
      by_cases h : s ≤ ((K : ℤ) - 1 - k).toNat
      · rw [if_pos (show 0 ≤ k ∧ k + s + 1 ≤ K by omega), if_pos h]
        congr 2
        omega
      · rw [if_neg (show ¬ (0 ≤ k ∧ k + s + 1 ≤ K) by omega), if_neg h]
        simp
    rw [hc, hx']
    push_cast
    rw [hnr, show ((k : ℝ) + 1) * η = K * η + -((K - 1 - k) * η) by ring,
      show (k : ℝ) * η = K * η + -((K - 1 - k + 1) * η) by ring, Real.exp_add, Real.exp_add]
    ring

end w920300.v850939
