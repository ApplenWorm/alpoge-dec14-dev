module
public import P.M65123
public import P.M51577
public import P.M14505

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086.w431956
open w357961 w357961.w080701 w903466 w883580.Field

theorem w171290 {τ τ' h h' : ℝ} (hτ : 0 ≤ τ) (w632879 : τ ≤ τ') (hh : 0 ≤ h) (w502788 : h ≤ h') :
    w001460 τ h ≤ w001460 τ' h' := by
  unfold w001460
  apply Real.sqrt_le_sqrt
  have h1 : τ ^ ((3 : ℝ) / 4) ≤ τ' ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow hτ w632879 (by norm_num)
  have h2 : τ * h ≤ τ' * h' := mul_le_mul w632879 w502788 hh (le_trans hτ w632879)
  linarith

theorem w403796 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L) {Y N' : ℕ} (hY : 2 ≤ Y)
    (hN : 2 ≤ N') :
    Fintype.card ((m : w.w451229 Y N') → Fin (w855532.size (m : v642603))) = Y * (w.w116540 Y N' * w.w116540 Y N') := by
  have hd : Fintype.card w.D ≠ 0 := by
    haveI := w.ω.index_nonempty
    exact Fintype.card_ne_zero
  have hM : 2 ≤ w.w116540 Y N' := by
    unfold w178017.w116540
    have h1 : Y * N' ≤ (Y * N') ^ Fintype.card w.D := Nat.le_self_pow hd _
    have h2 : Y * N' / Y = N' := Nat.mul_div_cancel_left _ (by omega)
    calc 2 ≤ N' := hN
      _ = Y * N' / Y := h2.symm
      _ ≤ (Y * N') ^ Fintype.card w.D / Y := Nat.div_le_div_right h1
  unfold w178017.w451229
  exact w883580.w443948 hY hM

theorem w685366 {Y N' P n c₁ d r : ℕ} (hd : 1 ≤ d) (hY : 1 ≤ Y) (w498202 : Y < P)
    (hr : r * P ^ (n + 1) = (c₁ * P ^ (n + 1)) ^ d) (hc : c₁ * P ^ (n + 1) ≤ Y * N') :
    P ^ (n + 1) * (P ^ n * (r * r)) ≤ Y * ((Y * N') ^ d / Y * ((Y * N') ^ d / Y)) := by
  obtain ⟨A', hA'⟩ : Y ∣ (Y * N') ^ d := Dvd.dvd.pow (dvd_mul_right Y N') (by omega)
  have w157548 : (Y * N') ^ d / Y = A' := by rw [hA', Nat.mul_div_cancel_left _ (by omega)]
  rw [w157548]
  have hP : 0 < P := by omega
  have key : (r * P ^ (n + 1)) ^ 2 ≤ ((Y * N') ^ d) ^ 2 := by
    rw [hr]; exact Nat.pow_le_pow_left (Nat.pow_le_pow_left hc d) 2
  rw [hA'] at key
  apply Nat.le_of_mul_le_mul_left _ hP
  calc P * (P ^ (n + 1) * (P ^ n * (r * r))) = (r * P ^ (n + 1)) ^ 2 := by ring
    _ ≤ (Y * A') ^ 2 := key
    _ = Y * (Y * (A' * A')) := by ring
    _ ≤ P * (Y * (A' * A')) := Nat.mul_le_mul_right _ w498202.le

theorem w571668 {Y M : ℕ} (hY : 1 ≤ Y) (hM : 1 ≤ M) :
    Real.log ((Y * (M * M) : ℕ) : ℝ) ≤ 2 * Real.log ((Y : ℝ) * M) := by
  have hY' : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have e : (2 : ℝ) * Real.log ((Y : ℝ) * M) = Real.log (((Y : ℝ) * M) ^ 2) := by
    rw [Real.log_pow]; push_cast; ring
  rw [e]
  push_cast
  apply Real.log_le_log (by positivity)
  have h : (Y : ℝ) * (M * M) * 1 ≤ (Y : ℝ) * (M * M) * Y :=
    mul_le_mul_of_nonneg_left hY' (by positivity)
  nlinarith [h]

end w883580.Field.v690086.w431956
