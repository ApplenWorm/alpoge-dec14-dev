module
public import P.M73343

@[expose] public section

open Finset

namespace w439130.w409989

namespace w030325

theorem w639810 (N : ℕ) :
    ∑ l ∈ Ioc 1 (N + 1), ((l : ℝ) ^ 2)⁻¹ ≤ 2 / 3 - 2 / (2 * N + 3) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_Ioc_succ_top (by omega)]
    have key : (((N + 1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 2 / (2 * N + 3) - 2 / (2 * (N + 1 : ℕ) + 3) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), inv_eq_one_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

theorem w896643 (N : ℕ) : ∑ l ∈ Ioc 1 N, ((l : ℝ) ^ 2)⁻¹ ≤ 2 / 3 := by
  rcases N with _ | N
  · norm_num
  · exact (w639810 N).trans (by linarith [show (0 : ℝ) ≤ 2 / (2 * N + 3) by positivity])

theorem v812981 (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ∑ l ∈ n.primeFactors, (1 / l : ℝ) ≤ 2 / 3 * N := by
  classical
  have hsum : ∀ n ∈ Ioc 0 N, ∑ l ∈ n.primeFactors, (1 / l : ℝ) =
      ∑ l ∈ Ioc 1 N, if l.Prime ∧ l ∣ n then (l : ℝ)⁻¹ else 0 := by
    intro n hn
    rw [mem_Ioc] at hn
    rw [← sum_filter]
    simp only [one_div]
    congr 1
    ext l
    simp only [mem_filter, mem_Ioc, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hl, hln, -⟩
      exact ⟨⟨hl.one_lt, (Nat.le_of_dvd hn.1 hln).trans hn.2⟩, hl, hln⟩
    · rintro ⟨-, hl, hln⟩
      exact ⟨hl, hln, hn.1.ne'⟩
  rw [sum_congr rfl hsum, sum_comm]
  calc ∑ l ∈ Ioc 1 N, ∑ n ∈ Ioc 0 N, (if l.Prime ∧ l ∣ n then (l : ℝ)⁻¹ else 0)
      ≤ ∑ l ∈ Ioc 1 N, (N : ℝ) * ((l : ℝ) ^ 2)⁻¹ := by
        refine sum_le_sum fun l _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        have hcard : #{n ∈ Ioc 0 N | l.Prime ∧ l ∣ n} ≤ N / l := by
          rw [← Nat.Ioc_filter_dvd_card_eq_div]
          exact card_le_card fun n hn => by
            simp only [mem_filter] at hn ⊢
            exact ⟨hn.1, hn.2.2⟩
        calc (#{n ∈ Ioc 0 N | l.Prime ∧ l ∣ n} : ℝ) * (l : ℝ)⁻¹
            ≤ ((N / l : ℕ) : ℝ) * (l : ℝ)⁻¹ := by gcongr
          _ ≤ (N / l : ℝ) * (l : ℝ)⁻¹ := by gcongr; exact Nat.cast_div_le
          _ = N * ((l : ℝ) ^ 2)⁻¹ := by ring
    _ = N * ∑ l ∈ Ioc 1 N, ((l : ℝ) ^ 2)⁻¹ := by rw [mul_sum]
    _ ≤ N * (2 / 3) := by gcongr; exact w896643 N
    _ = 2 / 3 * N := by ring

end w030325

theorem w731461 : w030325 := by
  classical
  intro N
  set f : ℕ → ℝ := fun n => ∑ l ∈ n.primeFactors, (1 / l : ℝ) with hf
  have w181343 : {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ (7 / 8 : ℝ) ≤ f n} =
      ((Ioc 0 N).filter fun n => (7 / 8 : ℝ) ≤ f n : Finset ℕ) := by
    ext n
    simp only [Set.mem_ofPred_eq, coe_filter, mem_Ioc]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2, h3⟩
  rw [w181343, Set.ncard_coe_finset]
  have w201631 : ∀ n ∈ Ioc 0 N, 0 ≤ f n := fun n _ => sum_nonneg fun l _ => by positivity
  have w921094 : (7 / 8 : ℝ) * #((Ioc 0 N).filter fun n => (7 / 8 : ℝ) ≤ f n) ≤
      ∑ n ∈ Ioc 0 N, f n := by
    calc (7 / 8 : ℝ) * #((Ioc 0 N).filter fun n => (7 / 8 : ℝ) ≤ f n)
        = ∑ n ∈ (Ioc 0 N).filter (fun n => (7 / 8 : ℝ) ≤ f n), (7 / 8 : ℝ) := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ n ∈ (Ioc 0 N).filter (fun n => (7 / 8 : ℝ) ≤ f n), f n :=
          sum_le_sum fun n hn => (mem_filter.1 hn).2
      _ ≤ ∑ n ∈ Ioc 0 N, f n :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n hn _ => w201631 n hn
  have w785228 := w030325.v812981 N
  linarith

end w439130.w409989
