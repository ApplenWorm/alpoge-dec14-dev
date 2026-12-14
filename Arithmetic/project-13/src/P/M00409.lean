import P.M70776
import P.M23878

open scoped BigOperators
noncomputable section

namespace w439130.E.w178017
open w357961 w357961.w075803 w357961.w075803.w700974

theorem w387030 {J : ℝ} (w513829 : 0 ≤ J) {P : Nat.Primes} (hP : P ∈ w716541 J) :
    ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  have hP' : (P : ℕ) ∈ (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime :=
      Finset.mem_subtype.1 hP
  rw [Finset.mem_filter, Finset.mem_Icc] at hP'
  obtain ⟨⟨h1, h2⟩, -⟩ := hP'
  exact ⟨h1, Nat.ceil_le.1 h1, (Nat.le_floor_iff (by positivity)).1 h2⟩

theorem w522980 (J : ℝ) : (w716541 J).card = w473136 J := by
  unfold w716541
  convert Finset.card_subtype Nat.Prime ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter
      Nat.Prime) using 1
  all_goals first
    | rfl
    | (simp only [w473136, Finset.filter_filter, and_self])
    | (simp [w473136, Finset.filter_filter])
    | (congr 1; ext; simp)

end w439130.E.w178017

namespace w439130.E.w178017.w727035
open w439130.E w357961 w357961.w075803 w357961.w075803.w700974

theorem w180942 : w535710 := by
  intro J w513829
  have h1 : (1 : ℝ) ≤ J := le_trans (by norm_num) w513829
  have hx : (1 : ℝ) ≤ J ^ 10 := one_le_pow₀ h1
  set m := ⌊J ^ 10⌋₊ with hm
  have hlt : J ^ 10 < m + 1 := Nat.lt_floor_add_one _
  have hle : (m : ℝ) ≤ J ^ 10 := Nat.floor_le (le_trans zero_le_one hx)
  have hsub : w357961.w080701.w816080.w440245 m ⊆
      (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime := by
    refine Finset.filter_subset_filter _ fun q hq => ?_
    obtain ⟨w094685, w423175⟩ := Finset.mem_Ioc.1 hq
    refine Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hlt.le.trans (by exact_mod_cast w094685)), Nat.le_floor ?_⟩
    have : (q : ℝ) ≤ 2 * m := by exact_mod_cast w423175
    linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
  have w103511 : J ^ 10 ≤ 2 * (m : ℝ) := by linarith
  exact (w357961.w080701.w816080.w104838 w513829 w103511).trans
      (Nat.cast_le.2 (Finset.card_le_card hsub))

theorem w631276 : w166753 := by
  intro hW J w513829 B hB
  have h1 : (1 : ℝ) ≤ J := le_trans (by norm_num) w513829
  have w632629 : (0 : ℝ) < J := lt_of_lt_of_le one_pos h1
  have w365400 : (0 : ℝ) < J ^ 10 := pow_pos w632629 10
  refine ⟨?_, ?_⟩
  · have hn : (w716541 J).card ≤ ((w716541 J) \ B).card + B.card := Finset.card_le_card_sdiff_add_card
    have hr : ((w716541 J).card : ℝ) ≤ (((w716541 J) \ B).card : ℝ) + B.card := by exact_mod_cast hn
    rw [w522980] at hr
    have w004267 := hW J w513829
    have h4 : (3 : ℝ) ≤ J ^ 4 := le_trans (by linarith) (le_self_pow₀ h1 (by norm_num))
    have h5 : 3 * J ^ 5 ≤ J ^ 9 := by
      calc 3 * J ^ 5 ≤ J ^ 4 * J ^ 5 := mul_le_mul_of_nonneg_right h4 (pow_pos w632629 5).le
        _ = J ^ 9 := by ring
    linarith
  · intro P hP
    obtain ⟨ha, hA, w347809⟩ := w387030 w632629.le hP
    refine ⟨hA, w347809, ha, ?_⟩
    have hP0 : 0 < ((P : ℕ) : ℝ) := lt_of_lt_of_le w365400 hA
    have w667311 : Real.log 2 ≤ Real.log J := Real.log_le_log (by norm_num) (by linarith)
    calc Real.log ((P : ℕ) : ℝ) ≤ Real.log (2 * J ^ 10) := Real.log_le_log hP0 w347809
      _ = Real.log 2 + 10 * Real.log J := by
        rw [Real.log_mul (by norm_num) w365400.ne', Real.log_pow]; push_cast; ring
      _ ≤ 11 * Real.log J := by linarith

end w439130.E.w178017.w727035
