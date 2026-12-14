module
public import P.M60849

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped BigOperators
namespace w883580.Field.v690086
open w883580

namespace w963741

theorem w660967 {η : ℝ} (hη : η < 1) : (1 - η) * (Real.exp η - 1) ≤ η := by
  have hpos := Real.exp_pos η
  have h := Real.add_one_le_exp (-η)
  rw [Real.exp_neg] at h
  have h1 : (-η + 1) * Real.exp η ≤ (Real.exp η)⁻¹ * Real.exp η :=
    mul_le_mul_of_nonneg_right h hpos.le
  rw [inv_mul_cancel₀ hpos.ne', neg_add_eq_sub] at h1
  have h2 : (1 - η) * (Real.exp η - 1) = (1 - η) * Real.exp η - (1 - η) := by ring
  linarith

theorem telescope (g : w566519) {m n : ℕ} (hmn : m ≤ n) :
    (1 - g.η) * (g.β * Real.exp (n * g.η) - g.β * Real.exp (m * g.η)) ≤
      ∑ i ∈ Finset.Ico m n, g.η * (g.β * Real.exp (i * g.η)) := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ico_succ_top hmn]
    have hE : Real.exp (((n + 1 : ℕ) : ℝ) * g.η) = Real.exp (n * g.η) * Real.exp g.η := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have w424931 := w660967 (η := g.η) (by linarith [g.w551512])
    have hB : 0 < g.β * Real.exp (n * g.η) := mul_pos g.w751549 (Real.exp_pos _)
    have h3 : (1 - g.η) * (g.β * Real.exp (((n + 1 : ℕ) : ℝ) * g.η) - g.β * Real.exp (n * g.η)) =
        (g.β * Real.exp (n * g.η)) * ((1 - g.η) * (Real.exp g.η - 1)) := by rw [hE]; ring
    have h4 : (g.β * Real.exp (n * g.η)) * ((1 - g.η) * (Real.exp g.η - 1)) ≤
        (g.β * Real.exp (n * g.η)) * g.η := mul_le_mul_of_nonneg_left w424931 hB.le
    nlinarith

theorem w706765 (g : w566519) {iA w563421 : ℕ} (htA : w563421 ≤ g.K) {a₂ : ℝ} {Q : ℕ}
    (h3 : 3 * (g.β * Real.exp (w563421 * g.η)) ≤ Q * (g.β * Real.exp (iA * g.η)))
    (ha : g.β * Real.exp (w563421 * g.η) ≤ a₂) :
    (g.w368565 iA w563421).w464261 (g.β * Real.exp (w563421 * g.η)) a₂ Q =
      ∑ i ∈ Finset.Ico iA w563421, g.η * (g.β * Real.exp (i * g.η)) := by
  have w094173 : Finset.Ico iA w563421 = (Finset.range g.K).filter (fun i => iA ≤ i ∧ i < w563421) := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
  rw [w094173, v088177.w464261, Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  have htop : 0 < g.β * Real.exp (w563421 * g.η) := mul_pos g.w751549 (Real.exp_pos _)
  have ha0 : 0 ≤ a₂ := le_trans htop.le ha
  by_cases hA : iA ≤ i ∧ i < w563421
  · have hmono : g.β * Real.exp (iA * g.η) ≤ g.β * Real.exp (i * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hA.1) g.w890138.le)) g.w751549.le
    have w113934 : g.β * Real.exp (i * g.η) ≤ g.β * Real.exp (w563421 * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hA.2.le) g.w890138.le)) g.w751549.le
    have w107372 : 3 * (g.β * Real.exp (w563421 * g.η)) / (Q : ℝ) ≤ g.β * Real.exp (i * g.η) := by
      rcases Nat.eq_zero_or_pos Q with hQ | hQ
      · subst hQ; simp only [Nat.cast_zero, div_zero]; exact (mul_pos g.w751549 (Real.exp_pos _)).le
      · have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
        rw [div_le_iff₀ hQ']
        nlinarith
    rw [if_pos w107372, if_pos hA]
    simp only [w566519.w368565, if_pos hA, Nat.cast_one, one_mul, NNReal.coe_one, mul_one]
    rw [min_eq_left (le_trans w113934 ha)]
  · rw [if_neg hA]
    split_ifs
    · simp only [w566519.w368565, if_neg hA, Nat.cast_zero, zero_mul, min_eq_left ha0, mul_zero]
    · rfl

end w963741

theorem w222467 (g : w566519) {iA w563421 : ℕ} (htA : w563421 ≤ g.K) {a₂ : ℝ} {Q : ℕ}
    (h3 : 3 * (g.β * Real.exp (w563421 * g.η)) ≤ Q * (g.β * Real.exp (iA * g.η)))
    (ha : g.β * Real.exp (w563421 * g.η) ≤ a₂) :
    (1 - g.η) * (g.β * Real.exp (w563421 * g.η) - g.β * Real.exp (iA * g.η)) ≤
        (g.w368565 iA w563421).w464261 (g.β * Real.exp (w563421 * g.η)) a₂ Q ∧
      0 ≤ (g.w368565 iA w563421).w464261 (g.β * Real.exp (w563421 * g.η)) a₂ Q := by
  rw [w963741.w706765 g htA h3 ha]
  refine ⟨?_, Finset.sum_nonneg fun i _ => ?_⟩
  · rcases le_total iA w563421 with h | h
    · exact w963741.telescope g h
    · rw [Finset.Ico_eq_empty_of_le h, Finset.sum_empty]
      have hle : g.β * Real.exp (w563421 * g.η) ≤ g.β * Real.exp (iA * g.η) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) g.w890138.le)) g.w751549.le
      have h1 : 0 ≤ 1 - g.η := by linarith [g.w551512]
      exact mul_nonpos_of_nonneg_of_nonpos h1 (by linarith)
  · exact mul_nonneg g.w890138.le (mul_nonneg g.w751549.le (Real.exp_pos _).le)

end w883580.Field.v690086
