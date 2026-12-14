import P.M59184
import P.M50171
import P.M01416
import P.M19417

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.w181844
variable [w439130.w181769.v080436]
open w903466
structure _root_.w439130.w181769.v037641 (s : Sc) (n C₀ p : ℕ) : Prop where
  w144903 : 10 ≤ s.J
  w115822 : 2 ≤ (w439130.w181769.v594492 s)
  w804391 : (n : ℝ) + 1 ≤ (w439130.w181769.v594492 s)
  w571296 : (w439130.w181769.v594492 s) ≤ s.lam
  sq_le : (w439130.w181769.v594492 s) ^ 2 ≤ s.J
  w002612 : 16 * s.lam ^ 2 * w927159 s ≤ 1
  w617991 : ∀ k ≤ 2 * n + 51, Real.log (s.v115716 n C₀ k) ≤ s.J
  w278835 : Real.log (p ^ n : ℕ) ≤ (w439130.w181769.v594492 s) ^ 2
  ratio : ∀ k, 2 * (s.v115716 n C₀ k : ℝ) * s.J ^ 5 ≤ s.v115716 n C₀ (k + 1)
  w299219 : ∀ k, 2 * (p : ℝ) ^ (n + 1) * s.J ^ 5 ≤ s.v115716 n C₀ (k + 1)
  w287106 : 1 ≤ p
theorem _root_.w439130.w181769.w289787 (c : ℕ)
    (w297025 : 4 * c + 1 ≤ w439130.w181769.v080436.be) : ∀ᶠ s : Sc in w439130.w181769.v620471, s.lam ^ c * w927159 s ≤
        s.w109547 c := by
  filter_upwards [w439130.w181769.w213420 c (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w163605 0 (w439130.w181769.w056155 (by norm_num))] with s h h0
  clear w297025
  exact h _ _ (by positivity) le_rfl le_rfl
theorem _root_.w439130.w181769.w807532 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [w439130.w181769.w488775 (n : ℝ)] [w439130.w181769.w488775 (C₀ : ℝ)] : ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ p :
        w353565 C₀ s.J, w439130.w181769.v037641 s n C₀ p.1 := by
  filter_upwards [w439130.w181769.w163605 10 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w580555,
    w439130.w181769.w028810 (n + 1) (w439130.w181769.w989761 n),
    w439130.w181769.w861565 1 2 (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w289787 3 (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w194841 16 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w537993 n (by omega : 1 ≤ C₀),
    w439130.w181769.w861565 ((2 * n + 52) * ((n + 4) * C₀ + 21)) 1 (w439130.w181769.w181118 n C₀)
        (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w028810 ((n + 4) * C₀ + 21) (w439130.w181769.w874155 n C₀)]
    with s w513829 ⟨ht, w326185, w308795⟩ hn hsq hκ w306891 ⟨_, w976504, hbase⟩ w463900 hc p
  set b : ℝ := (s.v929462 n C₀ : ℝ) with hb
  set A := 2 * s.J ^ C₀ with hA
  have hp : ((p.1 : ℕ) : ℝ) ≤ A := p.2.2
  have hp1 : 1 ≤ (p.1 : ℕ) := p.1.2.one_le
  have hA2 : 2 ≤ A := by linarith [one_le_pow₀ (n := C₀) (by linarith : 1 ≤ s.J)]
  have w697661 : 10 * s.J ^ 5 ≤ s.J ^ 20 :=
    calc 10 * s.J ^ 5 ≤ s.J * s.J ^ 5 := by gcongr
      _ = s.J ^ 6 := by ring
      _ ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hJ1 : 1 ≤ s.J ^ 5 := one_le_pow₀ (by linarith)
  have hb1 : 10 * s.J ^ 5 ≤ b :=
    w697661.trans ((le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))).trans hbase)
  have hb2 : 2 * ((p.1 : ℕ) : ℝ) ^ (n + 1) * s.J ^ 5 ≤ b :=
    calc 2 * ((p.1 : ℕ) : ℝ) ^ (n + 1) * s.J ^ 5 ≤ (A * A) * A ^ (n + 1) * s.J ^ 20 := by
          gcongr <;> nlinarith
      _ = A ^ (n + 3) * s.J ^ 20 := by ring
      _ ≤ b := hbase
  have w240261 : ∀ k, (s.v115716 n C₀ k : ℝ) = b ^ k + 2 := fun k => by simp [Sc.v115716, hb]
  have w051119 : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ (by linarith)
  refine ⟨w513829, ht, hn, w326185, by linarith, ?_, fun k hk => ?_, ?_, fun k => ?_, fun k => ?_, hp1⟩
  · have hti : s.w109547 3 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    calc 16 * s.lam ^ 2 * w927159 s ≤ s.lam * s.lam ^ 2 * w927159 s := by gcongr; exact w263417 s
      _ = s.lam ^ 3 * w927159 s := by ring
      _ ≤ 1 := hκ.trans hti
  · have hk' : (k : ℝ) + 1 ≤ 2 * n + 52 := by exact_mod_cast (by omega : k + 1 ≤ 2 * n + 52)
    calc Real.log (s.v115716 n C₀ k) ≤ Real.log (b ^ (k + 1)) :=
          Real.log_le_log (by rw [w240261]; positivity) (by rw [w240261, pow_succ]; nlinarith [w051119 k])
      _ = (k + 1) * s.w637976 n C₀ := by rw [Real.log_pow, Sc.w637976]; push_cast; rfl
      _ ≤ (2 * n + 52) * (((n + 4) * C₀ + 21) * (w439130.w181769.v594492 s)) := by
          gcongr
      _ ≤ s.J := by linarith
  · have hP : ((p.1 : ℕ) : ℝ) ^ n ≤ b :=
      calc ((p.1 : ℕ) : ℝ) ^ n ≤ ((p.1 : ℕ) : ℝ) ^ (n + 1) :=
            pow_le_pow_right₀ (by exact_mod_cast hp1) (by omega)
        _ ≤ b := by nlinarith [pow_pos (show (0 : ℝ) < (p.1 : ℕ) by exact_mod_cast hp1) (n + 1)]
    calc Real.log ((p.1 : ℕ) ^ n : ℕ) ≤ s.w637976 n C₀ :=
          Real.log_le_log (by positivity) (by rwa [Nat.cast_pow])
      _ ≤ (w439130.w181769.v594492 s) ^ 2 := by nlinarith
  · rw [w240261, w240261, pow_succ b]
    nlinarith [w051119 k, mul_le_mul_of_nonneg_left hb1 (zero_le_one.trans (w051119 k))]
  · rw [w240261, pow_succ b]
    nlinarith [w051119 k]
namespace v037641
variable {s : Sc} {n C₀ p : ℕ} (h : w439130.w181769.v037641 s n C₀ p)
include h
theorem _root_.w439130.w181769.v037641.w179413 : 2 ≤ s.J := by linarith [h.w144903]
theorem _root_.w439130.w181769.v037641.w746282 [NeZero p] : Real.log (Fintype.card (ZMod (p ^ n))) ≤
    s.J := by
  rw [ZMod.card]
  exact h.w278835.trans h.sq_le
theorem _root_.w439130.w181769.v037641.v467792 (a : ℕ) : 0 ≤ s.J⁻¹ ^ (a + 1) ∧ 10 * s.J⁻¹ ^ (a + 1) ≤
    s.J⁻¹ ^ a := by
  have w513829 : 0 < s.J := by linarith [h.w144903]
  refine ⟨by positivity, ?_⟩
  rw [pow_succ, mul_left_comm]
  exact mul_le_of_le_one_right (by positivity)
      (by rw [← div_eq_mul_inv, div_le_one w513829]; exact h.w144903)
end v037641
end w357961.w080701.w181844
