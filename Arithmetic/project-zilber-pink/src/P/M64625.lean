module
public import P.M25131
public import P.M90104
public import P.M83406
public import P.M11731
public import P.M01379

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace w883580.Field
open w357961
namespace w492705
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w035504 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.w555175 k),
    -∑ v, h.v319926 (E.z v) - c * (E.w492462 : ℝ) ^ 2 * Real.log (2 * E.H * (E.w492462 + 1)) ≤ h.w445346 (E.w915440 (2 * E.w492462)) := by
  obtain ⟨w809109, w916902, hnorm⟩ := w233020.w067184 h
  set K0 : ℝ := 2 * Real.log w809109 + 18 * Real.log 12 + 18 * Real.log (Fintype.card h.D) with hK0
  have w719804 : 0 ≤ Real.log w809109 := Real.log_nonneg w916902
  have w727569 : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  have w101032 : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
  have w057036 : 0 ≤ K0 := by rw [hK0]; linarith
  have w667311 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq : 0 ≤ K0 / Real.log 2 := div_nonneg w057036 w667311.le
  refine ⟨K0 / Real.log 2 + 22, by linarith, fun {k} E => ?_⟩
  set X : ℝ := Real.log (2 * E.H * (E.w492462 + 1)) with hX
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have hr0 : (0 : ℝ) ≤ E.w492462 := Nat.cast_nonneg _
  have hpos : 0 < 2 * (E.H : ℝ) * (E.w492462 + 1) := by positivity
  have hX2 : Real.log 2 ≤ X := Real.log_le_log (by norm_num) (by nlinarith)
  have w966046 : 0 ≤ X := le_trans w667311.le hX2
  obtain ⟨w364312, w358112⟩ := w816423.w591650 h E
  have w707371 : E.w915440 (2 * E.w492462) = (w982506.lam E.z E.R).v663963 (toF (w793363 E.w858857 E.R (2 * E.w492462))) :=
    w797651 (algebraMap (𝓞 L) L) E.tov999155 E.w858857 (fun v => E.cast v) E.one (2 * E.w492462)
  have w115161 : ∀ i j, NumberField.house ((w793363 E.w858857 E.R (2 * E.w492462) i j : 𝓞 L) : L) ≤
      (2 * (E.H : ℝ)) ^ (2 * E.w492462 - 1) :=
    fun i j => w706600 E.w858857 (H := (E.H : ℝ)) (fun v i j => E.bound v i j) E.R (2 * E.w492462) i j
  have hN1 : (1 : ℝ) ≤ w809109 * (2 * (E.H : ℝ)) ^ (2 * E.w492462 - 1) := by
    have : (1 : ℝ) ≤ (2 * (E.H : ℝ)) ^ (2 * E.w492462 - 1) := one_le_pow₀ (by linarith)
    nlinarith
  have hcomap := Ext.w102114 h.toExt (w982506.lam E.z E.R) w364312 (w793363 E.w858857 E.R (2 * E.w492462)) hN1
    (hnorm (w793363 E.w858857 E.R (2 * E.w492462)) _ w115161)
  have hcard : Fintype.card (w982506.w775258 E.R) = 2 * E.w492462 := w982506.w160833 _
  rw [hcard, Fintype.card_fin] at hcomap
  push_cast at hcomap
  rw [w707371]
  have w587115 : Real.log (w809109 * (2 * (E.H : ℝ)) ^ (2 * E.w492462 - 1)) ≤ Real.log w809109 + 2 * (E.w492462 : ℝ) * X := by
    have w021917 : 0 < 2 * (E.H : ℝ) := by linarith
    rw [Real.log_mul (by linarith) (pow_ne_zero _ w021917.ne'), Real.log_pow]
    have hl : Real.log (2 * (E.H : ℝ)) ≤ X := Real.log_le_log w021917 (by nlinarith)
    have w308160 : 0 ≤ Real.log (2 * (E.H : ℝ)) := Real.log_nonneg (by linarith)
    have hc : ((2 * E.w492462 - 1 : ℕ) : ℝ) ≤ 2 * (E.w492462 : ℝ) := by
      have : 2 * E.w492462 - 1 ≤ 2 * E.w492462 := Nat.sub_le _ _
      exact_mod_cast this
    have hc0 : (0 : ℝ) ≤ ((2 * E.w492462 - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have w575453 : w894435 (2 * E.w492462 + 2 * (2 * E.w492462)) ≤ 6 * (E.w492462 : ℝ) * (Real.log 12 + X) := by
    unfold w894435
    have he : ((2 * E.w492462 + 2 * (2 * E.w492462) : ℕ) : ℝ) = 6 * (E.w492462 : ℝ) := by push_cast; ring
    rw [he]
    rcases Nat.eq_zero_or_pos E.w492462 with h0 | h0
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ E.w492462 := by exact_mod_cast h0
      have hle : Real.log (2 * (6 * (E.w492462 : ℝ))) ≤ Real.log 12 + X := by
        rw [hX, ← Real.log_mul (by norm_num) hpos.ne']
        exact Real.log_le_log (by positivity) (by nlinarith)
      exact mul_le_mul_of_nonneg_left      hle (by positivity)
  have w459039 : 2 * (E.w492462 : ℝ) * Real.log (w809109 * (2 * (E.H : ℝ)) ^ (2 * E.w492462 - 1)) ≤
      2 * (E.w492462 : ℝ) * (Real.log w809109 + 2 * (E.w492462 : ℝ) * X) :=
    mul_le_mul_of_nonneg_left w587115 (by positivity)
  have w931733 : (E.w492462 : ℝ) ≤ (E.w492462 : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos E.w492462 with h0 | h0
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ E.w492462 := by exact_mod_cast h0
      nlinarith
  have w421781 : K0 ≤ K0 / Real.log 2 * X := by
    have := mul_le_mul_of_nonneg_left hX2 hq
    rwa [div_mul_cancel₀ _ w667311.ne'] at this
  have w979360 : (E.w492462 : ℝ) * K0 ≤ (E.w492462 : ℝ) ^ 2 * (K0 / Real.log 2 * X) :=
    le_trans (mul_le_mul_of_nonneg_right w931733 w057036) (mul_le_mul_of_nonneg_left w421781 (by positivity))
  have G2 : (E.w492462 : ℝ) * X ≤ (E.w492462 : ℝ) ^ 2 * X := mul_le_mul_of_nonneg_right w931733 w966046
  have w792351 : (E.w492462 : ℝ) * Real.log 12 * 18 + (E.w492462 : ℝ) * Real.log (Fintype.card h.D) * 18 +
      (E.w492462 : ℝ) * Real.log w809109 * 2 = (E.w492462 : ℝ) * K0 := by rw [hK0]; ring
  nlinarith [w459039, w575453, w979360, G2, w792351, w358112, hcomap]

end w492705
end w883580.Field
