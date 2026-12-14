module

public import P.M91245

namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w353565 v620471 w687751 w163605 w375901 w861565)
export _root_.w357961.w080701 (w194841)
end w357961.w534253.w357961.w080701
namespace w357961.w534253.w357961.w080701.Sc
export _root_.w357961.w080701.Sc (t w109547)
end w357961.w534253.w357961.w080701.Sc
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter
open scoped NNReal
noncomputable section
namespace w357961.w534253.w357961.w080701.v155653
open _root_.w357961 _root_.w357961.w080701

theorem w314219 {s : Sc} (h : 0 ≤ s.lam) (c : ℕ) : (s.w456816 c : ℝ) = s.w109547 c :=
  Real.coe_toNNReal _ (pow_nonneg (inv_nonneg.2 h) c)

theorem w625936 {s : Sc} (h : 0 < s.lam) (a b : ℕ) :
    s.w109547 (a + b) * s.lam ^ b = s.w109547 a := by
  rw [Sc.w109547, Sc.w109547, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ h.ne', one_pow, mul_one]

theorem w521046 {s : Sc} (h : 0 ≤ s.lam) (ht : 1 ≤ s.t) :
    (w999028 s.v066965 s.lam : ℝ) ≤ 2 * s.lam := by
  have e : s.v066965 ≤ 1 := pow_le_one₀ (inv_nonneg.2 (by unfold Sc.t at ht; linarith))
    (inv_le_one_of_one_le₀ ht)
  rw [w999028, Real.coe_toNNReal', v579514]
  exact max_le (by nlinarith) (by linarith)

theorem w180059 {C₀ : ℕ} (h₀ : 10 ≤ C₀) :
    ∀ᶠ s : Sc in v620471, ∀ r : ℕ, (r : ℝ) * s.w456816 16 ≤ s.lam ^ 4 →
      (r : ℝ) ≤ s.lam ^ 20 ∧ Real.log (2 * (s.w253057 C₀ + 1) * (2 * r)) ≤ s.lam ∧
      80 * (r : ℝ) ^ 3 ≤ s.w253057 C₀ + 1 ∧
      ∀ p : w353565 C₀ s.J, 16 * s.lam ^ 52 ≤ (p.1 : ℕ) ∧
        4 * (p.1 : ℕ) ≤ s.w253057 C₀ + 1 := by
  filter_upwards [w194841 1, w163605 8, w375901 60, w687751 80 60, w687751 16 52,
    w861565 (3 * C₀ + 2) 1] with s hl w513829 hA h80 w306891 w463900 r hr
  have lp : 0 < s.lam := one_pos.trans_le hl
  have e : s.w109547 16 * s.lam ^ 16 = 1 := w625936 lp 0 16
  rw [w314219 lp.le] at hr
  have w485580 : (r : ℝ) ≤ s.lam ^ 20 := by
    have := mul_le_mul_of_nonneg_right hr (pow_nonneg lp.le 16)
    rwa [mul_assoc, e, mul_one, ← pow_add] at this
  have w431512 : s.lam ^ 20 ≤ s.J := (pow_le_pow_right₀ hl (by norm_num)).trans hA.2.2
  have w261701 : s.J ≤ s.J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
  have w710860 : s.J ^ C₀ * 8 ≤ s.J ^ (3 * C₀) := by
    rw [show 3 * C₀ = C₀ + 2 * C₀ by ring, pow_add]
    exact mul_le_mul_of_nonneg_left (w513829.trans (le_self_pow₀ (by linarith) (by omega)))
      (by positivity)
  have S1 : (s.w253057 C₀ : ℝ) ≤ s.J ^ (3 * C₀) := Nat.floor_le (by positivity)
  have w649985 : s.J ^ (3 * C₀) < s.w253057 C₀ + 1 := Nat.lt_floor_add_one _
  refine ⟨w485580, ?_, ?_, fun p => ⟨by linarith [p.2.1], ?_⟩⟩
  · rcases r.eq_zero_or_pos with rfl | w460362
    · simpa using lp.le
    have x : 2 * ((s.w253057 C₀ : ℝ) + 1) * (2 * r) ≤ s.J ^ (3 * C₀ + 2) := by
      have w214124 : 0 ≤ s.J ^ (3 * C₀) := by positivity
      rw [pow_add, pow_two]
      calc _ ≤ 2 * (2 * s.J ^ (3 * C₀)) * (2 * s.J) := by gcongr <;> linarith
        _ ≤ _ := by
          nlinarith [mul_nonneg (mul_nonneg w214124 (by linarith : (0 : ℝ) ≤ s.J)) (sub_nonneg.2 w513829)]
    refine (Real.log_le_log (by positivity) x).trans ?_
    rw [Real.log_pow]; push_cast; simpa [Sc.t] using w463900
  · nlinarith [pow_le_pow_left₀ r.cast_nonneg w485580 3]
  · refine Nat.le_succ_of_le (Nat.le_floor ?_)
    push_cast; linarith [p.2.2]

end w357961.w534253.w357961.w080701.v155653
