module
public import P.M45816
public import P.M50171
public import P.M90324
public import P.M84941

@[expose] public section
open Filter
open scoped NNReal
noncomputable section
namespace w357961.w080701.v155653
variable [w439130.w181769.v080436]
theorem _root_.w439130.w181769.w521046 {s : Sc} (h : 0 ≤ s.lam) (ht : 1 ≤ (w439130.w181769.v594492 s)) : (w999028 (w439130.w181769.v066965 s) s.lam : ℝ) ≤ 2 * s.lam := by
  have η₁ : (w439130.w181769.v066965 s) ≤ 1 := pow_le_one₀ (inv_nonneg.2 (zero_le_one.trans ht)) (inv_le_one_of_one_le₀ ht)
  rw [w999028, Real.coe_toNNReal', max_le_iff, v579514]
  exact ⟨by nlinarith, by positivity⟩
theorem _root_.w439130.w181769.w901658 {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [w439130.w181769.w488775 (C₀ : ℝ)] : ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ r : ℕ, (r : ℝ) * s.w456816 16 ≤ s.lam ^ 4 →
    (r : ℝ) ≤ s.lam ^ 20 ∧ Real.log (2 * (s.w253057 C₀ + 1) * (2 * r)) ≤ s.lam ∧ 80 * (r : ℝ) ^ 3 ≤ s.w253057 C₀ + 1 ∧
      ∀ p : w353565 C₀ s.J, 16 * s.lam ^ 52 ≤ (p.1 : ℕ) ∧ 4 * (p.1 : ℕ) ≤ s.w253057 C₀ + 1 := by
  filter_upwards [w439130.w181769.w659038,
    w439130.w181769.w194841 1 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w687751 80 60 (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w687751 16 52 (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w687751 8 20 (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w163605 8 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w861565 (3 * C₀ + 1) 1 (w439130.w181769.w339333 (C₀ : ℝ)) (w439130.w181769.v836415 (by intro _ _; omega))]
    with s w946225 hl h₁ h₂ h₃ w513829 w463900 r hr
  have pos : 0 < s.lam := one_pos.trans_le hl
  have J₁ : 1 ≤ s.J := by linarith
  have count : (r : ℝ) ≤ s.lam ^ 20 := by
    have := mul_le_mul_of_nonneg_right hr (pow_nonneg pos.le 16)
    rwa [w314219 pos.le, mul_assoc, w625936 pos 0 16, Sc.w109547, pow_zero, mul_one, ← pow_add] at this
  have low : s.J ^ (3 * C₀) ≤ s.w253057 C₀ + 1 := (Nat.lt_floor_add_one _).le
  have high : (s.w253057 C₀ : ℝ) ≤ s.J ^ (3 * C₀) := Nat.floor_le (by positivity)
  have one : 1 ≤ s.J ^ (3 * C₀) := one_le_pow₀ J₁
  have self : ∀ k, k ≠ 0 → s.J ≤ s.J ^ k := fun k hk => le_self_pow₀ J₁ hk
  refine ⟨count, ?_, ?_, fun p => ⟨h₂.trans ((self C₀ (by omega)).trans p.2.1), ?_⟩⟩
  · have le : 2 * ((s.w253057 C₀ : ℝ) + 1) * (2 * r) ≤ s.J ^ (3 * C₀ + 1) :=
      calc 2 * ((s.w253057 C₀ : ℝ) + 1) * (2 * r) ≤ 2 * (2 * s.J ^ (3 * C₀)) * (2 * s.lam ^ 20) := by gcongr; linarith
        _ = s.J ^ (3 * C₀) * (8 * s.lam ^ 20) := by ring
        _ ≤ s.J ^ (3 * C₀) * s.J := by gcongr
        _ = s.J ^ (3 * C₀ + 1) := (pow_succ _ _).symm
    rcases r.eq_zero_or_pos with rfl | hr₀
    · simpa using pos.le
    refine (Real.log_le_log (by positivity) le).trans ?_
    rw [Real.log_pow]
    exact (mul_le_mul_of_nonneg_left w946225 (by positivity)).trans (by simpa using w463900)
  · calc 80 * (r : ℝ) ^ 3 ≤ 80 * (s.lam ^ 20) ^ 3 := by gcongr
      _ = 80 * s.lam ^ 60 := by ring
      _ ≤ s.w253057 C₀ + 1 := h₁.trans ((self _ (by omega)).trans low)
  · have : 4 * ((p.1 : ℕ) : ℝ) ≤ s.w253057 C₀ + 1 :=
      calc 4 * ((p.1 : ℕ) : ℝ) ≤ 8 * s.J ^ C₀ := by linarith [p.2.2]
        _ ≤ s.J ^ (2 * C₀) * s.J ^ C₀ := by gcongr; exact w513829.trans (self _ (by omega))
        _ = s.J ^ (3 * C₀) := by ring
        _ ≤ s.w253057 C₀ + 1 := low
    exact_mod_cast this
end w357961.w080701.v155653
