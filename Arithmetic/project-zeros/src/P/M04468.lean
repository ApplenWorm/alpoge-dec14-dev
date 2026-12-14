module

public import P.M13618
public import P.M57761
public import P.M81948
public import P.M10503
public import P.M76808

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v173046.w618544

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.v477383 w920300.v173046 w920300.v173046.w811983

variable {w : w883580.w178017}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

theorem w443023 {sc : w816080} (w890153 : w648824.w841544 sc) (v : v617641) (ρ₀ : ℝ≥0)
    (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.w514595 sc (Q α) (g α)) (w463900 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : w131897 → ∀ α, ZMod (Q' α)) (A : w131897 → ∀ α, ZMod (Q α)) (w493827 : w369767 (v908891 X A)) :
    w.v090508 (w667609 v ρ₀ (w122678 ρ₀ J) (v908891 X A)) (2 * sc.T ^ (1 / 100 : ℝ) * sc.G) ((2 * sc.T ^ (1 / 100 : ℝ) * sc.G) ^ 9 / 10 ^ 9) (2 / sc.T) := by
  have w798747 : (10 : ℝ) ^ 5000 ≤ sc.T := w890153.1
  have w404670 : 0 < sc.T := lt_of_lt_of_le (by positivity) w798747
  set a : ℝ := sc.T ^ (1 / 1000 : ℝ) with w112074
  have ha0 : 0 < a := Real.rpow_pos_of_pos w404670 _
  have w404379 : a ^ 1000 = sc.T := by
    rw [w112074, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
    norm_num
  have hb : sc.T ^ (1 / 100 : ℝ) = a ^ 10 := by
    rw [w112074, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
    norm_num
  have w837709 : 10 ^ 5 ≤ a := by
    by_contra hlt
    push_neg at hlt
    have h : a ^ 1000 < (10 ^ 5) ^ 1000 := pow_lt_pow_left₀ hlt ha0.le (by norm_num)
    rw [w404379, ← pow_mul] at h
    exact absurd w798747 (not_le.2 h)
  clear w798747
  have w350689 : 1 ≤ a := le_trans (by norm_num) w837709
  have w743664 : a ^ 1000 ≤ sc.G := by rw [w404379]; exact sc.w935568
  have w417284 : 1 ≤ sc.G := le_trans (one_le_pow₀ w350689) w743664
  have w401770 : (0 : ℝ) ≤ ρ₀ := ρ₀.2
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have w694965 : (r : ℝ) + ρ₀ ≤ a := hρ
  obtain ⟨-, w547519⟩ := w849858.w466229 (K := (r : ℝ) + ρ₀) w837709 w743664 (by positivity) hr0 (by linarith) w694965
  have w201026 := w554097.w268579 w837709 w743664 hr0 w401770 w694965
  rw [hb]
  set S₁ : ℝ := 2 * a ^ 10 * sc.G with hS₁
  have w934358 : a ^ 10 ≤ S₁ := by
    have h := mul_le_mul_of_nonneg_left w417284 (pow_nonneg ha0.le 10)
    rw [hS₁]
    nlinarith [pow_nonneg ha0.le 10]
  have w754179 : (10 : ℝ) ^ 50 ≤ a ^ 10 := by
    calc (10 : ℝ) ^ 50 = (10 ^ 5) ^ 10 := by norm_num
      _ ≤ a ^ 10 := pow_le_pow_left₀ (by norm_num) w837709 10
  have hS1 : 10 ^ 9 ≤ S₁ := le_trans (by norm_num) (le_trans w754179 w934358)
  have w962639 : 1 ≤ S₁ := le_trans (by norm_num) hS1
  have hS0 : 0 < S₁ := by linarith
  obtain ⟨ω, hω⟩ := w849858.w852047 ((S₁ ^ 9) ^ 140)
  have w080981 : w142918 (S₁ ^ 9) S₁ S₁⁻¹ :=
    { w414919 := le_trans (by norm_num) (le_trans hS1 (le_self_pow₀ w962639 (by norm_num)))
      w890057 := hS1
      w163366 := le_self_pow₀ w962639 (by norm_num)
      w252365 := pow_le_pow_right₀ w962639 (by norm_num)
      w458423 := by rw [one_div]
      w922889 := inv_le_one_of_one_le₀ w962639
      w644784 := ⟨ω, hω⟩ }
  have hH : Real.log (∏ α, (Q α : ℝ)) ≤ a ^ 2 := by
    rw [Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
    calc ∑ α, Real.log (Q α : ℝ) ≤ ∑ _α : Φ × Fin (r + 1), a := Finset.sum_le_sum fun α _ => w463900 α
      _ = (Fintype.card (Φ × Fin (r + 1)) : ℝ) * a := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ a * a := mul_le_mul_of_nonneg_right hnm ha0.le
      _ = a ^ 2 := by ring
  have w794159 : v542217 (w122678 ρ₀ J) (a ^ 10 * sc.G) (a ^ 10 * sc.G ^ 2) (1 / sc.T) := by
    have h := w513167.w955490 w890153 ρ₀ hρ J hnm
    rw [hb] at h
    exact h
  have haS : a ≤ S₁ := le_trans (le_self_pow₀ w350689 (by norm_num)) w934358
  have w604852 : 0 ≤ Real.log (S₁ ^ 9) := Real.log_nonneg (one_le_pow₀ w962639)
  have hD : a ^ 10 * sc.G ^ 2 + (r + 1) * S₁ ^ 6 * Real.log (S₁ ^ 9) ≤ S₁ ^ 9 / 10 ^ 9 := by
    have h1 : (r + 1) * S₁ ^ 6 * Real.log (S₁ ^ 9) ≤ (r + 2) * S₁ ^ 6 * Real.log (S₁ ^ 9) := by
      have : 0 ≤ S₁ ^ 6 * Real.log (S₁ ^ 9) := mul_nonneg (by positivity) w604852
      nlinarith
    linarith
  have w775088 := w740131.w468996 (q' := Q') w080981 v ρ₀ (by linarith) w350689 haS hH w201026 hD w794159
  have happ := w775088 (v908891 X A) w493827
  refine w883580.w178017.v090508.mono _ happ w201026 hD ?_
  have w639332 : 2 * ((r : ℝ) + ρ₀) + r + 1 ≤ 4 * a := by linarith
  have h4 : 4 * a * sc.T ≤ S₁ := by
    rw [← w404379, hS₁]
    have w004267 : (2 : ℝ) ≤ a ^ 9 := le_trans (by linarith) (le_self_pow₀ w350689 (by norm_num))
    have e : 2 * a ^ 10 * a ^ 1000 = (2 * a ^ 9) * (a * a ^ 1000) := by ring
    have hA : 0 ≤ a * a ^ 1000 := by positivity
    have h5 : 4 * a * a ^ 1000 ≤ 2 * a ^ 10 * a ^ 1000 := by
      rw [e]
      nlinarith
    have w911673 : 2 * a ^ 10 * a ^ 1000 ≤ 2 * a ^ 10 * sc.G := mul_le_mul_of_nonneg_left w743664 (by positivity)
    linarith
  have h7 : (2 * ((r : ℝ) + ρ₀) + r + 1) * S₁⁻¹ ≤ 1 / sc.T := by
    have w376869 : (2 * ((r : ℝ) + ρ₀) + r + 1) * S₁⁻¹ ≤ 4 * a * S₁⁻¹ :=
      mul_le_mul_of_nonneg_right w639332 (inv_nonneg.2 hS0.le)
    have w004267 : 4 * a * S₁⁻¹ ≤ 1 / sc.T := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ hS0 w404670]
      linarith
    linarith
  have e2 : 2 / sc.T = 1 / sc.T + 1 / sc.T := by ring
  rw [e2]
  linarith

end w920300.v173046.w618544
