module
public import P.M85044
public import P.M90104
public import P.M83406
public import P.M11731
public import P.M01379

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace w883580.Field.w696189.w098341
open w357961 w903466 v767560

namespace w833672

theorem w377493 (H w492462 : ℕ) (hH : 1 ≤ H) :
    Real.log 2 ≤ Real.log (2 * H * ((w492462 : ℝ) + 1)) := by
  have w119855 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have w835017 : (0 : ℝ) ≤ w492462 := Nat.cast_nonneg _
  exact Real.log_le_log (by norm_num) (by nlinarith)

theorem w197253 (H w492462 : ℕ) (hH : 1 ≤ H) {x : ℝ} (hx : 0 ≤ x) :
    x ≤ x / Real.log 2 * Real.log (2 * H * ((w492462 : ℝ) + 1)) := by
  have w667311 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2 := w377493 H w492462 hH
  calc x = x / Real.log 2 * Real.log 2 := by rw [div_mul_cancel₀ _ w667311.ne']
    _ ≤ x / Real.log 2 * Real.log (2 * H * ((w492462 : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left h2 (div_nonneg hx w667311.le)

theorem w648637 (H w492462 e : ℕ) (hH : 1 ≤ H) (he : e - 1 ≤ 2 * w492462) {w809109 : ℝ} (w916902 : 1 ≤ w809109) :
    ((2 * w492462 : ℕ) : ℝ) * Real.log (w809109 * (2 * (H : ℝ)) ^ (e - 1)) ≤
      2 * (Real.log w809109 / Real.log 2) * (((w492462 : ℝ) + 1) ^ 2 * Real.log (2 * H * ((w492462 : ℝ) + 1))) +
        4 * (((w492462 : ℝ) + 1) ^ 2 * Real.log (2 * H * ((w492462 : ℝ) + 1))) := by
  have w119855 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have w835017 : (0 : ℝ) ≤ w492462 := Nat.cast_nonneg _
  set ℓ := Real.log (2 * H * ((w492462 : ℝ) + 1)) with hℓ
  have w122429 : 0 ≤ ℓ := le_trans (Real.log_nonneg (by norm_num)) (w377493 H w492462 hH)
  have w262404 : 0 ≤ Real.log w809109 := Real.log_nonneg w916902
  have w414723 := w197253 H w492462 hH w262404
  rw [← hℓ] at w414723
  have w587115 : Real.log (w809109 * (2 * (H : ℝ)) ^ (e - 1)) =
      Real.log w809109 + ((e - 1 : ℕ) : ℝ) * Real.log (2 * (H : ℝ)) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have he1 : ((e - 1 : ℕ) : ℝ) ≤ 2 * w492462 := by exact_mod_cast he
  have w682681 : 0 ≤ Real.log (2 * (H : ℝ)) := Real.log_nonneg (by linarith)
  have w570154 : Real.log (2 * (H : ℝ)) ≤ ℓ := Real.log_le_log (by linarith) (by nlinarith)
  have w105579 : ((e - 1 : ℕ) : ℝ) * Real.log (2 * (H : ℝ)) ≤ (2 * w492462) * ℓ :=
    mul_le_mul he1 w570154 w682681 (by positivity)
  have w358612 := mul_le_mul_of_nonneg_left w105579 (by positivity : (0 : ℝ) ≤ 2 * w492462)
  have w087246 := mul_le_mul_of_nonneg_left w414723 (by positivity : (0 : ℝ) ≤ 2 * w492462)
  have w671926 : 0 ≤ Real.log w809109 / Real.log 2 := div_nonneg w262404 (Real.log_pos (by norm_num)).le
  have w862949 : (w492462 : ℝ) * (Real.log w809109 / Real.log 2 * ℓ) ≤ ((w492462 : ℝ) + 1) ^ 2 * (Real.log w809109 / Real.log 2 * ℓ) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have w343697 : (w492462 : ℝ) * w492462 * ℓ ≤ ((w492462 : ℝ) + 1) ^ 2 * ℓ :=
    mul_le_mul_of_nonneg_right (by nlinarith) w122429
  rw [w587115]; push_cast
  linarith only [w087246, w358612, w862949, w343697]

theorem w716618 (H w492462 e : ℕ) (hH : 1 ≤ H) (he1 : 1 ≤ e) (w441559 : e ≤ 2 * w492462) :
    3 * w894435 (e + 2 * (2 * w492462)) ≤ 72 * (((w492462 : ℝ) + 1) ^ 2 * Real.log (2 * H * ((w492462 : ℝ) + 1))) := by
  have w119855 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have w835017 : (0 : ℝ) ≤ w492462 := Nat.cast_nonneg _
  have w285002 := w377493 H w492462 hH
  set ℓ := Real.log (2 * H * ((w492462 : ℝ) + 1)) with hℓ
  have w122429 : 0 ≤ ℓ := le_trans (Real.log_nonneg (by norm_num)) w285002
  have hm1 : (1 : ℝ) ≤ (e : ℝ) + 2 * (2 * w492462) := by
    have : (1 : ℝ) ≤ e := by exact_mod_cast he1
    linarith
  have w829658 : (e : ℝ) + 2 * (2 * w492462) ≤ 6 * ((w492462 : ℝ) + 1) := by
    have : (e : ℝ) ≤ 2 * w492462 := by exact_mod_cast w441559
    linarith
  have w376869 : Real.log (8 * (2 * H * ((w492462 : ℝ) + 1))) = 3 * Real.log 2 + ℓ := by
    rw [Real.log_mul (by norm_num) (by positivity), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast; ring
  have hle : Real.log (2 * ((e : ℝ) + 2 * (2 * w492462))) ≤ Real.log (8 * (2 * H * ((w492462 : ℝ) + 1))) :=
    Real.log_le_log (by linarith) (by nlinarith)
  have w463900 : Real.log (2 * ((e : ℝ) + 2 * (2 * w492462))) ≤ 4 * ℓ := by linarith
  have w823810 : 0 ≤ Real.log (2 * ((e : ℝ) + 2 * (2 * w492462))) := Real.log_nonneg (by linarith)
  have hmul : ((e : ℝ) + 2 * (2 * w492462)) * Real.log (2 * ((e : ℝ) + 2 * (2 * w492462))) ≤
      (6 * ((w492462 : ℝ) + 1)) * (4 * ℓ) := mul_le_mul w829658 w463900 w823810 (by linarith)
  have hnl : ((w492462 : ℝ) + 1) * ℓ ≤ ((w492462 : ℝ) + 1) ^ 2 * ℓ :=
    mul_le_mul_of_nonneg_right (by nlinarith) w122429
  simp only [w894435]; push_cast
  linarith only [hmul, hnl]

theorem w067031 (H w492462 e : ℕ) (hH : 1 ≤ H) (w441559 : e ≤ 2 * w492462) {x : ℝ} (hx : 0 ≤ x) :
    3 * ((e : ℝ) + 2 * (2 * w492462)) * x ≤
      18 * (x / Real.log 2) * (((w492462 : ℝ) + 1) ^ 2 * Real.log (2 * H * ((w492462 : ℝ) + 1))) := by
  have w835017 : (0 : ℝ) ≤ w492462 := Nat.cast_nonneg _
  have hxB := w197253 H w492462 hH hx
  set ℓ := Real.log (2 * H * ((w492462 : ℝ) + 1)) with hℓ
  have w122429 : 0 ≤ ℓ := le_trans (Real.log_nonneg (by norm_num)) (w377493 H w492462 hH)
  have hB0 : 0 ≤ x / Real.log 2 := div_nonneg hx (Real.log_pos (by norm_num)).le
  have w829658 : (e : ℝ) + 2 * (2 * w492462) ≤ 6 * ((w492462 : ℝ) + 1) := by
    have : (e : ℝ) ≤ 2 * w492462 := by exact_mod_cast w441559
    linarith
  have r1 : ((e : ℝ) + 2 * (2 * w492462)) * x ≤ (6 * ((w492462 : ℝ) + 1)) * (x / Real.log 2 * ℓ) :=
    mul_le_mul w829658 hxB hx (by linarith)
  have r2 : ((w492462 : ℝ) + 1) * (x / Real.log 2 * ℓ) ≤ ((w492462 : ℝ) + 1) ^ 2 * (x / Real.log 2 * ℓ) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  linarith only [r1, r2]

end w833672

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w773698 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.w555175 k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.w492462 →
    -h.w445346 (E.w915440 e) ≤ w102631 h c E := by
  obtain ⟨w809109, w916902, hnorm⟩ := w233020.w067184 h
  have w667311 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have w743039 : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  have w262404 : 0 ≤ Real.log w809109 := Real.log_nonneg w916902
  have w671926 : 0 ≤ Real.log w809109 / Real.log 2 := div_nonneg w262404 w667311.le
  have hB0 : 0 ≤ Real.log (Fintype.card h.D) / Real.log 2 := div_nonneg w743039 w667311.le
  refine ⟨2 * (Real.log w809109 / Real.log 2) + 76 + 18 * (Real.log (Fintype.card h.D) / Real.log 2),
    by positivity, ?_⟩
  intro k E e he1 w441559
  obtain ⟨hw, w605702⟩ := w816423.w591650 h E
  have w707371 : E.w915440 e =
      (w982506.lam E.z E.R).v663963 ((w793363 E.w858857 E.R e).map (algebraMap (𝓞 L) L)) :=
    w797651 (algebraMap (𝓞 L) L) E.tov999155 E.w858857 E.cast E.one e
  have w119855 : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have w462571 : (1 : ℝ) ≤ (2 * (E.H : ℝ)) ^ (e - 1) := one_le_pow₀ (by linarith)
  have hN : (1 : ℝ) ≤ w809109 * (2 * (E.H : ℝ)) ^ (e - 1) := one_le_mul_of_one_le_of_one_le w916902 w462571
  have hnt : w027489 (v675756 h.b (toF (w793363 E.w858857 E.R e))) (w809109 * (2 * (E.H : ℝ)) ^ (e - 1)) :=
    hnorm _ _ (fun i j => w706600 E.w858857 E.bound E.R e i j)
  have key := Ext.w102114 h.toExt _ hw (w793363 E.w858857 E.R e) hN hnt
  have hG : h.w445346 ((w982506.lam E.z E.R).v663963 (toF (w793363 E.w858857 E.R e))) = h.w445346 (E.w915440 e) := by
    rw [w707371]
  have w014406 : Fintype.card (w982506.w775258 E.R) = 2 * E.w492462 := w982506.w160833 E.R
  rw [hG, w014406, Fintype.card_fin] at key
  have l1 := w833672.w648637 E.H E.w492462 e E.one_le (by omega) w916902
  have w079641 := w833672.w716618 E.H E.w492462 e E.one_le he1 w441559
  have w166225 := w833672.w067031 E.H E.w492462 e E.one_le w441559 w743039
  unfold w102631
  push_cast at key l1
  linarith only [key, w605702, l1, w079641, w166225]

end w883580.Field.w696189.w098341
