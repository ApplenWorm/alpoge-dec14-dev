import P.M21861
import P.M50171
import P.M74777
import P.M74735

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.v645675
variable [w439130.w181769.v080436]
open w903466
variable {A : v746865} {d : v622112 A} {C : ℝ} {n C₀ : ℕ}
theorem _root_.w439130.w181769.w822944 (hA : w339979 d C) (c : ℕ)
    [w439130.w181769.w488775 (C : ℝ)] : ∃ C' : ℕ, C' = 7 * c + 1 ∧
        (∀ᶠ s : Sc in w439130.w181769.v620471, ∀ {k : ℕ} (E : v746865.w494126 A k) (R Q : ℕ),
    1 ≤ Q → (∀ v, E.R v = R) → (∀ v, E.w858857 v = !![1, ((v : ℕ) : ℤ); 0, 1]) → E.H = k → (k : ℝ) ≤
        s.lam ^ c →
    (R : ℝ) ≤ s.lam ^ c → d.D (E.v892529 (v385319 (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (w225675 (E.v892529 (v385319 (Q, 1))).w219048 *
          (∑ v, w225675 (E.z v).w219048 - w225675 (E.v892529 (v385319 (Q, 1))).w219048)) +
      s.lam ^ C') := by
  refine ⟨7 * c + 1, by omega, ?_⟩
  filter_upwards [w439130.w181769.w194841 (8 * C) (w439130.w181769.w359130 C),
    w439130.w181769.w194841 1 (w439130.w181769.w056155 (by norm_num))] with s hC h1 k E R Q hQ hR hg
        hH hk hR'
  refine (w482066 hA E hQ hR hg).trans (add_le_add_right ?_ _)
  have hl : 1 ≤ s.lam ^ c := one_le_pow₀ h1
  have := hA.nonneg
  have h₀ : 0 ≤ w023137 C k R k := by
    have h₃ : 0 ≤ Real.log (2 * k) := by exact_mod_cast Real.log_natCast_nonneg (2 * k)
    have h₄ : 0 ≤ Real.log (2 * k * R) := by exact_mod_cast Real.log_natCast_nonneg (2 * k * R)
    unfold w023137
    positivity
  calc (k + 1) * w023137 C k R E.H ≤ (s.lam ^ c + s.lam ^ c) * (4 * C * (s.lam ^ c) ^ 6) := by
        rw [hH]
        gcongr
        exact w537286 hA.nonneg hl hk hR'
    _ = 8 * C * s.lam ^ (7 * c) := by ring
    _ ≤ s.lam * s.lam ^ (7 * c) := by gcongr
    _ = s.lam ^ (7 * c + 1) := by ring
variable (hA : w339979 d C) (h₀ : 10 ≤ C₀)
include h₀
theorem _root_.w439130.w181769.w197660 (C₁ : ℝ)
    [w439130.w181769.w488775 (C₁ : ℝ)] : ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ k Q : ℕ, 1 ≤ Q → (k : ℝ) ≤ s.lam →
        Real.log Q ≤ C₁ * s.J →
    w953472 (s.w109547 1) fun p : w353565 C₀ s.J => ∀ v : Fin k, ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := by
  filter_upwards [w439130.w181769.w082124 h₀,
    w439130.w181769.w163605 (2 * C₁ + 2) (w439130.w181769.w718734 C₁),
    w439130.w181769.w687751 1 2 (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w580555] with s hn hC h2 ⟨ht, w326185, w308795⟩ k Q hQ hk w463900
  have hl : 0 < s.lam := by linarith
  have w513829 : 1 ≤ s.J := by linarith
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have one : ∀ v : Fin k, w953472 (s.w109547 2) fun p : w353565 C₀ s.J =>
      ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := fun v => by
    refine w953472.w162647 (by omega) ?_
    have w573381 : ((v : ℕ) : ℝ) ≤ s.J := (Nat.cast_le.2 v.2.le).trans (hk.trans w308795)
    have w961853 : (0 : ℝ) ≤ (v : ℕ) := Nat.cast_nonneg _
    have h₁ : Real.log |(((Q : ℤ) + (v : ℕ) : ℤ) : ℝ)| ≤ Real.log Q + (v : ℕ) := by
      push_cast
      rw [abs_of_pos (by linarith)]
      calc Real.log (Q + (v : ℕ)) ≤ Real.log (Q * ((v : ℕ) + 1)) :=
            Real.log_le_log (by linarith) (by nlinarith)
        _ = Real.log Q + Real.log ((v : ℕ) + 1) := Real.log_mul (by linarith) (by linarith)
        _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (v : ℕ) + 1 by linarith)]
    have h₂ : s.J ^ 2 ≤ s.w109547 2 * s.J ^ 9 := by
      rw [Sc.w109547, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      calc s.J ^ 2 * s.lam ^ 2 ≤ s.J ^ 2 * s.J := by gcongr; linarith
        _ = s.J ^ 3 := by ring
        _ ≤ _ := pow_le_pow_right₀ w513829 (by norm_num)
    have h₃ : 0 ≤ s.w109547 2 := by unfold Sc.w109547; positivity
    calc _ ≤ (2 * C₁ + 2) * s.J := by linarith
      _ ≤ s.J * s.J := by gcongr
      _ ≤ s.w109547 2 * s.J ^ 9 := by rwa [← sq]
      _ ≤ _ := by gcongr
  refine (w953472.w104199 one).mono ?_ fun _ h => h
  calc k * s.w109547 2 ≤ s.lam * s.lam⁻¹ ^ 2 := by unfold Sc.w109547; gcongr
    _ = s.w109547 1 := by unfold Sc.w109547; field_simp
include hA
end w357961.w080701.v645675
