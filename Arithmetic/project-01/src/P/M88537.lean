module
public import P.M84161
public import P.M50171
public import P.M84917
public import P.M22128

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.v887503
variable [w439130.w181769.v080436]
open w903466
structure _root_.w439130.w181769.w885911 (s : Sc) : Prop where
  t : 100 ≤ (w439130.w181769.v594492 s)
  lam : 100 * (w439130.w181769.v594492 s) ^ 2 ≤ s.lam
  J : s.lam ≤ s.J
theorem _root_.w439130.w181769.w803629 : ∀ᶠ s : Sc in w439130.w181769.v620471, w439130.w181769.w885911 s := by
  filter_upwards [w439130.w181769.w028810 100 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w861565 100 2 (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w580555] with s h₁ h₂ h₃ using ⟨h₁, h₂, h₃.2.2⟩
namespace w885911
variable {s : Sc} (h : w439130.w181769.w885911 s)
include h
theorem _root_.w439130.w181769.w885911.w162176 : 0 < (w439130.w181769.v594492 s) := by linarith [h.t]
theorem _root_.w439130.w181769.w885911.w772309 : 100 * (w439130.w181769.v594492 s) ≤ (w439130.w181769.v594492 s) ^ 2 := by nlinarith [h.t]
theorem _root_.w439130.w181769.w885911.w641148 : 100 ≤ s.lam := by nlinarith [h.t, h.lam, h.w772309]
theorem _root_.w439130.w181769.w885911.v207317 : 1 ≤ s.lam := by linarith [h.w641148]
theorem _root_.w439130.w181769.w885911.w885716 : 0 < s.lam := by linarith [h.w641148]
theorem _root_.w439130.w181769.w885911.w317451 (a : ℕ) : 0 < (w439130.w181769.w485201 s) a := pow_pos (inv_pos.2 h.w162176) a
theorem _root_.w439130.w181769.w885911.w606793 (c : ℕ) : 0 < s.w109547 c := pow_pos (inv_pos.2 h.w885716) c
theorem _root_.w439130.w181769.w885911.w841343 {a b : ℕ} (hab : a ≤ b) : (w439130.w181769.w485201 s) b ≤ (w439130.w181769.w485201 s) a :=
  pow_le_pow_of_le_one (inv_pos.2 h.w162176).le (inv_le_one_of_one_le₀ (by linarith [h.t])) hab
theorem _root_.w439130.w181769.w885911.w685472 {a b : ℕ} (hab : a ≤ b) : s.w109547 b ≤ s.w109547 a :=
  pow_le_pow_of_le_one (inv_pos.2 h.w885716).le (inv_le_one_of_one_le₀ h.v207317) hab
theorem _root_.w439130.w181769.w885911.w827727 (c : ℕ) : s.w109547 c ≤ 1 := h.w685472 (Nat.zero_le c)
theorem _root_.w439130.w181769.w885911.w424891 : s.lam * s.w109547 1 = 1 := by rw [Sc.w109547, pow_one, mul_inv_cancel₀ h.w885716.ne']
theorem _root_.w439130.w181769.w885911.w318629 (r a : ℕ) : (w439130.w181769.v594492 s) ^ r * (w439130.w181769.w485201 s) (a + r) = (w439130.w181769.w485201 s) a := by
  rw [w439130.w181769.w485201, w439130.w181769.w485201, pow_add, mul_left_comm, ← mul_pow, mul_inv_cancel₀ h.w162176.ne', one_pow, mul_one]
theorem _root_.w439130.w181769.w885911.w086418 (a : ℕ) : 100 * (w439130.w181769.w485201 s) (a + 1) ≤ (w439130.w181769.w485201 s) a := by
  rw [← h.w318629 1 a, pow_one]
  exact mul_le_mul_of_nonneg_right h.t (h.w317451 _).le
theorem _root_.w439130.w181769.w885911.w644248 {a b : ℕ} (hab : a < b) : 100 * (w439130.w181769.w485201 s) b ≤ (w439130.w181769.w485201 s) a :=
  le_trans (mul_le_mul_of_nonneg_left (h.w841343 hab) (by norm_num)) (h.w086418 a)
theorem _root_.w439130.w181769.w885911.w952470 {a : ℕ} (ha : 0 < a) : 100 * (w439130.w181769.w485201 s) a ≤ 1 := h.w644248 ha
theorem _root_.w439130.w181769.w885911.v049081 {a b : ℕ} (hab : a ≤ b) : s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h.v207317 hab
theorem _root_.w439130.w181769.w885911.w165315 {a b : ℕ} (hab : a < b) : 100 * s.lam ^ a ≤ s.lam ^ b :=
  calc 100 * s.lam ^ a ≤ s.lam * s.lam ^ a := mul_le_mul_of_nonneg_right h.w641148 (pow_pos h.w885716 a).le
    _ = s.lam ^ (a + 1) := (pow_succ' _ _).symm
    _ ≤ s.lam ^ b := h.v049081 hab
theorem _root_.w439130.w181769.w885911.v523752 (a : ℕ) : 1 ≤ s.lam ^ a := one_le_pow₀ h.v207317
theorem _root_.w439130.w181769.w885911.w720961 {a b m : ℕ} (ha : a < m) (hb : b < m) : s.lam ^ a + s.lam ^ b ≤ s.lam ^ m := by
  linarith [h.w165315 ha, h.w165315 hb, h.v523752 m]
theorem _root_.w439130.w181769.w885911.w941266 : 100 * (s.lam * (w439130.w181769.v594492 s) ^ 2) ≤ s.lam ^ 2 := by nlinarith [h.lam, h.w885716]
theorem _root_.w439130.w181769.w885911.w603497 : s.J ≤ s.J ^ 3 := le_self_pow₀ (h.v207317.trans h.J) three_ne_zero
theorem _root_.w439130.w181769.w885911.w643295 : s.J ≤ 2 * s.J ^ 2 := by nlinarith [h.J, h.v207317]
end w885911
theorem _root_.w439130.w181769.w937791 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) (m : ℕ)
    [w439130.w181769.w488775 (n : ℝ)] [w439130.w181769.w488775 (C₀ : ℝ)] (hm : m ≤ 2 * n + 51) : ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ k ≤ m,
    400 * Real.log (s.v929462 n C₀ ^ k + 2 : ℕ) ≤ (w439130.w181769.v594492 s) ^ 2 := by
  filter_upwards [w439130.w181769.w537993 n h,
    w439130.w181769.w028810 (400 * ((m + 1) * ((n + 4) * C₀ + 21))) (w439130.w181769.w218897 n C₀ hm),
    w439130.w181769.w028810 1 (w439130.w181769.w056155 (by norm_num))] with s hD ht h1 k hk
  have hb : (3 : ℝ) ≤ s.v929462 n C₀ := by
    have := Real.log_le_self (x := s.v929462 n C₀) (Nat.cast_nonneg _)
    have := hD.1
    unfold Sc.w637976 at this
    linarith
  have w462571 : (1 : ℝ) ≤ s.v929462 n C₀ ^ k := one_le_pow₀ (by linarith)
  have hle : ((s.v929462 n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.v929462 n C₀ ^ (m + 1) :=
    calc ((s.v929462 n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.v929462 n C₀ * s.v929462 n C₀ ^ k := by push_cast; nlinarith
      _ ≤ s.v929462 n C₀ ^ (m + 1) := by rw [← pow_succ']; exact pow_le_pow_right₀       (by linarith) (by omega)
  calc 400 * Real.log (s.v929462 n C₀ ^ k + 2 : ℕ) ≤ 400 * ((m + 1) * s.w637976 n C₀) := by
        have := Real.log_le_log (by positivity) hle
        rw [Real.log_pow] at this
        push_cast at this ⊢
        unfold Sc.w637976
        linarith
    _ ≤ 400 * ((m + 1) * (((n + 4) * C₀ + 21) * (w439130.w181769.v594492 s))) := by gcongr; exact hD.2.1
    _ = 400 * ((m + 1) * ((n + 4) * C₀ + 21)) * (w439130.w181769.v594492 s) := by ring
    _ ≤ (w439130.w181769.v594492 s) ^ 2 := by rw [sq]; gcongr
theorem _root_.w439130.w181769.w026092 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [w439130.w181769.w488775 (n : ℝ)] : ∀ᶠ s : Sc in w439130.w181769.v620471, 1 ≤ s.v929462 n C₀ := by
  filter_upwards [w439130.w181769.w537993 n h,
    w439130.w181769.w028810 1 (w439130.w181769.w056155 (by norm_num))] with s hD ht
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  have := hD.1
  rw [Sc.w637976, h0, Nat.cast_zero, Real.log_zero] at this
  linarith
end w357961.w080701.v887503
