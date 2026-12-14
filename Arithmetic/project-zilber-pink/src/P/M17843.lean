module
public import P.M33057
public import P.M75466
public import P.M42902
public import P.M27182
public import P.M07097

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w883580.Field
namespace w738321

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w224038 (k : ℕ) : Function.Injective fun v : Fin k => ((w080701.v645675.v272779 k v : ℤ) : L) := by
  intro a b h
  simp only [w080701.v645675.v272779, Int.cast_neg, Int.cast_natCast, neg_inj, Nat.cast_inj] at h
  exact Fin.ext h

def w159935 (w : w178017 L) {k : ℕ} (hk : 1 ≤ k) (z : Fin k → w.W.M.F) (R : ℕ) (hf : ∀ v, w.w152852 (z v))
    (hz : ∀ v, w904492.w327685 (z v) R) : w.w555175 k where
  tov999155 := w080701.v645675.w480057 (w224038 k) z R hz
  w858857 v := !![1, ((v : ℕ) : 𝓞 L); 0, 1]
  cast v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [w080701.v645675.w480057, w837720, toF]
  one v := by simp [Matrix.det_fin_two]
  fin := hf
  H := k
  one_le := hk
  bound v i j := by
    have w573381 : ((v : ℕ) : ℝ) ≤ k := by exact_mod_cast v.2.le
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    fin_cases i <;> fin_cases j
    · simpa using (show NumberField.house (((1 : ℤ) : L)) ≤ k by rw [NumberField.house_intCast]; simpa using hk')
    · simpa using (show NumberField.house ((((v : ℕ) : ℤ) : L)) ≤ k by rw [NumberField.house_intCast]; simpa using w573381)
    · simpa using (show NumberField.house (((0 : ℤ) : L)) ≤ k by rw [NumberField.house_intCast]; simp)
    · simpa using (show NumberField.house (((1 : ℤ) : L)) ≤ k by rw [NumberField.house_intCast]; simpa using hk')

theorem w115757 (w : w178017 L) {k : ℕ} (E : w.w555175 k) (hg : ∀ v, E.w858857 v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) :
    w.w152852 (E.v892529 ((Q : L), 1)) ∧ w904492.w327685 (E.v892529 ((Q : L), 1)) E.w492462 ∧
      (E.v892529 ((Q : L), 1)).v463997 = ∑ v, (E.z v).v463997 := by
  have hoff : E.w932892 ((Q : L), 1) := w904102.w903612 w.tov166225 E hg hQ
  have hp0 : ((Q : L), (1 : L)) ≠ 0 := hoff.1
  refine ⟨w888500.w893040 w.tov166225 E hoff, ?_, ?_⟩
  · rw [← w904492.v999155.w775319 _ hoff]; exact w904492.v999155.w093978 _ hp0
  · rw [← w904492.v999155.w775319 _ hoff]; exact w904492.v999155.w818702 _ hp0

theorem w176657 (w : w178017 L) {k : ℕ} (E : w.w555175 k) {R Q : ℕ} {z : w.W.M.F} {l B' : ℝ} (w578897 : 1 ≤ k)
    (w146387 : 1 ≤ Q) (w181890 : (E.w492462 : ℝ) = k * R) (hH : E.H = k) (hDz : ∀ v, w.v319926 (E.z v) = w.v319926 z)
    (w201816 : w.v319926 z ≤ l * B') (w031107 : 0 ≤ l * B') (hc0 : 0 ≤ w.w809109) :
    w.w113777 w.w809109 E (Q + k) ≤ w.w809109 / 1000 * (2000 * ((k : ℝ) * R + 1) ^ 2 * ((k : ℝ) * (l * B') + ((k : ℝ) * R + 1) ^ 2 *
      (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k))) := by
  have w942730 : (1 : ℝ) ≤ k := by exact_mod_cast w578897
  have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast w146387
  have w221876 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have w890963 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg w942730
  have w071735 : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg hQR
  unfold v166225.w113777
  rw [Finset.sum_congr rfl (fun v _ => hDz v), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, w181890, hH]
  have hK1 : (1 : ℝ) ≤ (k : ℝ) * R + 1 := by nlinarith
  have w186242 : (2 : ℝ) ≤ 2 * (k : ℝ) * ((k : ℝ) * R + 1) := by nlinarith
  have w203211 : Real.log 2 ≤ Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) := Real.log_le_log (by norm_num) w186242
  have w823810 : 0 ≤ Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) := le_trans (Real.log_nonneg (by norm_num)) w203211
  have w305288 : Real.log ((Q + k : ℕ) : ℝ) ≤ Real.log 2 + Real.log Q + Real.log k := by
    rw [← Real.log_mul (by norm_num) (by linarith), ← Real.log_mul (by positivity) (by linarith)]
    apply Real.log_le_log (by positivity)
    push_cast
    nlinarith
  have w817123 : 0 ≤ Real.log ((Q + k : ℕ) : ℝ) := Real.log_nonneg (by norm_cast; omega)
  have w745081 : ((k : ℝ) * R + 1) * Real.log ((Q + k : ℕ) : ℝ) ≤
      ((k : ℝ) * R + 1) ^ 2 * (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k) := by
    have h1 : ((k : ℝ) * R + 1) * Real.log ((Q + k : ℕ) : ℝ) ≤ ((k : ℝ) * R + 1) ^ 2 * Real.log ((Q + k : ℕ) : ℝ) := by
      have : (k : ℝ) * R + 1 ≤ ((k : ℝ) * R + 1) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this w817123
    have h2 : ((k : ℝ) * R + 1) ^ 2 * Real.log ((Q + k : ℕ) : ℝ) ≤
        ((k : ℝ) * R + 1) ^ 2 * (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have w892758 : (k : ℝ) * w.v319926 z ≤ k * (l * B') := mul_le_mul_of_nonneg_left w201816 (by positivity)
  have w745310 : 0 ≤ (k : ℝ) * (l * B') := mul_nonneg (by positivity) w031107
  have w597482 : 0 ≤ ((k : ℝ) * R + 1) ^ 2 * (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k) := by
    positivity
  have w660186 : (k : ℝ) * w.v319926 z + ((k : ℝ) * R + 1) ^ 2 * Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) +
      ((k : ℝ) * R + 1) * Real.log ((Q + k : ℕ) : ℝ) ≤
      2 * ((k : ℝ) * (l * B') + ((k : ℝ) * R + 1) ^ 2 *
        (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k)) := by
    have h3 : ((k : ℝ) * R + 1) ^ 2 * Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) ≤
        ((k : ℝ) * R + 1) ^ 2 * (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hK2 : 0 ≤ w.w809109 * ((k : ℝ) * R + 1) ^ 2 := by positivity
  calc w.w809109 * ((k : ℝ) * R + 1) ^ 2 * ((k : ℝ) * w.v319926 z + ((k : ℝ) * R + 1) ^ 2 *
        Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + ((k : ℝ) * R + 1) * Real.log ((Q + k : ℕ) : ℝ))
      ≤ w.w809109 * ((k : ℝ) * R + 1) ^ 2 * (2 * ((k : ℝ) * (l * B') + ((k : ℝ) * R + 1) ^ 2 *
        (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k))) :=
        mul_le_mul_of_nonneg_left w660186 hK2
    _ = _ := by ring

end w738321
end w883580.Field.v690086
