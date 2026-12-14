import P.M74246
import P.M66878

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w816080
open w357961

theorem w456246 : w042132 := by
  intro _ A d T K a Q' y e hK hQ hV
  have hq : (1 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.one_lt
  have w190203 : (0 : ℝ) < ((a.q : ℕ) : ℝ) := one_pos.trans hq
  have w463900 : 0 < Real.log ((a.q : ℕ) : ℝ) := Real.log_pos hq
  have w513829 : 0 ≤ K.J := hK.w705503.le
  have hQR : (K.Q : ℝ) ^ 12 ≤ (Q' : ℝ) := by exact_mod_cast hQ
  have w417636 : K.J / (Q' : ℝ) ≤ K.J / (K.Q : ℝ) ^ 12 := div_le_div_of_nonneg_left w513829 (hK.w654653 12) hQR
  have w970897 : (0 : ℝ) < (Q' : ℝ) := (hK.w654653 12).trans_le hQR
  have w159769 : ∀ x : ℤ, |(x : ℝ)| ≤ Real.exp (w439130.v023688 x) := by
    intro x
    unfold w439130.v023688
    rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
    exact le_max_right _ _
  have hy : ∀ v l, |(y v l : ℝ)| ≤ ((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
    intro v l
    have h2 := (hV.adm v l).2
    have h3 : w439130.v023688 (y v l) ≤ e v l * Real.log ((a.q : ℕ) : ℝ) + K.J / (K.Q : ℝ) ^ 12 := by
      have h4 : w439130.v023688 (y v l) - e v l * Real.log ((a.q : ℕ) : ℝ) ≤ K.J / (Q' : ℝ) := by
        rw [le_div_iff₀ w970897]
        linarith
      linarith
    calc |(y v l : ℝ)| ≤ Real.exp (w439130.v023688 (y v l)) := w159769 _
      _ ≤ Real.exp (e v l * Real.log ((a.q : ℕ) : ℝ) + K.J / (K.Q : ℝ) ^ 12) := Real.exp_le_exp.2 h3
      _ = ((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log w190203]
  have he : ∀ v l, e v l ≤ a.w892880 l := by
    intro v l
    have h1 := (hV.adm v l).1
    have h2 := (a.w382937 l).1
    have hk : 0 ≤ (1 : ℝ) / (T.k : ℝ) := by positivity
    have h3 : (e v l : ℝ) * Real.log ((a.q : ℕ) : ℝ) ≤ (a.w892880 l : ℝ) * Real.log ((a.q : ℕ) : ℝ) := by
      nlinarith
    exact_mod_cast le_of_mul_le_mul_right h3 w463900
  refine ⟨he, fun v l => ?_, ?_, fun v w573381 => ?_⟩
  ·
    show |((w136368 (a.q : ℕ) a.w892880 y e v l : ℤ) : ℝ)| ≤ ((a.q : ℕ) : ℝ) ^ a.w892880 l * Real.exp (K.J / (K.Q : ℝ) ^ 12)
    simp only [w136368]
    push_cast
    calc |(y v l : ℝ) * ((a.q : ℕ) : ℝ) ^ (a.w892880 l - e v l)|
        = |(y v l : ℝ)| * ((a.q : ℕ) : ℝ) ^ (a.w892880 l - e v l) := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg w190203.le _)]
      _ ≤ (((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12)) * ((a.q : ℕ) : ℝ) ^ (a.w892880 l - e v l) :=
          mul_le_mul_of_nonneg_right (hy v l) (pow_nonneg w190203.le _)
      _ = ((a.q : ℕ) : ℝ) ^ a.w892880 l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
          rw [mul_right_comm, pow_mul_pow_sub _ (he v l)]
  ·
    funext l
    simp [w136368, hV.zero]
  ·
    have hs : e v = 0 := hV.small v w573381
    refine ⟨y v, fun l => ?_, ?_⟩
    · simpa [hs] using hy v l
    · funext l
      simp [w136368, hs]

end w439130.E.w816080
