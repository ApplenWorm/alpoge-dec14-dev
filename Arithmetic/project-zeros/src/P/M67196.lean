module
public import P.M57794
public import P.M11413
public import P.M21259
public import P.M52419
public import P.M13152
public import P.M54655
public import P.M92136
public import P.M28129
public import P.M07097

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace w920300.v493898.w704916

open w357961 w883580 w883580.Field w903466

namespace w134787
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L) {k : ℕ}

theorem w207777 (E : h.w555175 k) (R : ℕ) (hz : ∀ v, w904492.w327685 (E.z v) R) :
    w868153 h E E.z R = w569962.w868010 E (fun _ => 1) (R : ℤ) (w779527 k R) := by
  rw [w805038 h E E.z R hz]
  simp only [w569962.w868010, w569962.w211527, w206966, Nat.cast_one, mul_one]

theorem w509369 (E : h.w555175 k) (R : ℕ) (hz : ∀ v, w904492.w327685 (E.z v) R) : h.W.v968609 (w528054 h E E.z R) := by
  have hw : h.W.v968609 (w868153 h E E.z R) := by
    rw [w207777 h E R hz]
    exact w569962.w683103 E _ _ _
  unfold w528054
  exact v747052.v968609.comap _ hw

theorem w387750 (E : h.w555175 k) (h₀ : E.w932892 (0, 1)) (R : ℕ)
    (hz : ∀ v, w904492.w327685 (E.z v) (R * (fun _ : Fin k => 1) v)) {r i : ℕ} (hi : i < r) :
    w569962.w888118 h i (w569962.w868010 E (fun _ => 1) (R : ℤ) r) =
      (E.v892529 (0, 1)).step (((k * R : ℕ) : ℝ) - ((r - 1 - i : ℕ) : ℝ)) := by
  have hte := w569962.w099942 E h₀ (fun _ => 1) (R : ℤ) (e := r) (i := i) hi.le
  have hf := w569962.w451322.w732536 E h₀ (fun _ => 1) R hz (r - 1 - i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hf
  rw [mul_comm R k] at hf
  have hr : r - 1 - i + 1 = r - i := by omega
  rw [hr] at hf
  rw [hf]
  simp only [w569962.w888118, hte, w569962.w593433]

theorem w839060 (E : h.w555175 k) (h₀ : E.w932892 (0, 1)) (R : ℕ) (hz : ∀ v, w904492.w327685 (E.z v) R) :
    ∑ i ∈ Finset.range (w779527 k R), h.w445346 (w569962.w888118 h i (w528054 h E E.z R)) = -h.v319926 (E.v892529 (0, 1)) := by
  let E' : h.w555175 k := { E with R := fun _ => R, int := hz }
  have h₀' : E'.w932892 (0, 1) := h₀
  have w423081 : E'.v892529 (0, 1) = E.v892529 (0, 1) := w569962.w451322.w633004 E (fun _ => R) hz h₀
  have w181890 : E'.w492462 = k * R := by simp [E', w904492.v999155.w492462]
  have w774704 := w696189.w687468 h E' (p := ((0 : L), (1 : L))) (by simp)
  rw [w904492.v999155.w775319 E'.tov999155 h₀', w423081, w181890] at w774704
  have w922698 : ∀ v, w904492.w327685 (E.z v) (R * (fun _ : Fin k => 1) v) := fun v => by simpa using hz v
  have hgr : ∀ i ∈ Finset.range (w779527 k R), h.w445346 (w569962.w888118 h i (w528054 h E E.z R)) =
      h.w445346 ((E.v892529 (0, 1)).step (((k * R : ℕ) : ℝ) - ((w779527 k R - 1 - i : ℕ) : ℝ))) := by
    intro i hi
    rw [w408457 h E h₀ E.z R i, w207777 h E R hz, w387750 h E h₀ R w922698 (Finset.mem_range.1 hi)]
  have w504173 := Finset.sum_range_reflect
    (fun j : ℕ => h.w445346 ((E.v892529 (0, 1)).step (((k * R : ℕ) : ℝ) - ((j : ℕ) : ℝ)))) (w779527 k R)
  try dsimp only at w504173
  rw [Finset.sum_congr rfl hgr, w504173, w774704, Finset.sum_neg_distrib, neg_neg]
  rw [show w779527 k R = 2 * (k * R) by unfold w779527; ring]

theorem w716618 (k R : ℕ) (hR : 1 ≤ R) :
    ((w779527 k R : ℕ) : ℝ) * (Nat.clog 2 (w779527 k R) : ℝ) * Real.log 2 ≤
      2 * k * (1 + Real.log (2 * k + 1) / Real.log 2) * R * Real.log (2 * R) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [w779527]
  have w667311 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have w633280 : Real.log 2 ≤ Real.log (2 * R) := Real.log_le_log (by norm_num) (by linarith)
  have hlk : 0 ≤ Real.log (2 * k + 1) := Real.log_nonneg (by linarith)
  have w999074 : ((w779527 k R : ℕ) : ℝ) = 2 * k * R := by simp [w779527]
  have w367731 : 1 < w779527 k R := by
    unfold w779527
    rw [mul_assoc]
    have := Nat.mul_le_mul hk hR
    omega
  have hc : (Nat.clog 2 (w779527 k R) : ℝ) * Real.log 2 ≤ Real.log (2 * (2 * k * R)) := by
    have hp := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) w367731
    have w462571 : 2 ^ Nat.clog 2 (w779527 k R) ≤ 2 * w779527 k R := by
      rcases Nat.eq_zero_or_pos (Nat.clog 2 (w779527 k R)) with h0 | h0
      · rw [h0]; omega
      · have he : Nat.clog 2 (w779527 k R) = (Nat.clog 2 (w779527 k R)).pred + 1 := (Nat.succ_pred_eq_of_pos h0).symm
        rw [he, pow_succ]
        omega
    have w850539 : (2 : ℝ) ^ Nat.clog 2 (w779527 k R) ≤ 2 * (2 * k * R) := by
      rw [← w999074]; exact_mod_cast w462571
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) w850539
  have w455866 : Real.log (2 * (2 * k * R)) ≤ (1 + Real.log (2 * k + 1) / Real.log 2) * Real.log (2 * R) := by
    have hsplit : Real.log (2 * (2 * (k : ℝ) * R)) = Real.log (2 * k) + Real.log (2 * R) := by
      rw [← Real.log_mul (by linarith) (by linarith)]; congr 1; ring
    have w058584 : Real.log (2 * (k : ℝ)) ≤ Real.log (2 * k + 1) := Real.log_le_log (by linarith) (by linarith)
    have hq : Real.log (2 * k + 1) ≤ Real.log (2 * k + 1) / Real.log 2 * Real.log (2 * R) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ w667311]
      exact mul_le_mul_of_nonneg_left w633280 hlk
    have hex : (1 + Real.log (2 * k + 1) / Real.log 2) * Real.log (2 * R) =
        Real.log (2 * R) + Real.log (2 * k + 1) / Real.log 2 * Real.log (2 * R) := by ring
    rw [hsplit, hex]
    linarith
  calc ((w779527 k R : ℕ) : ℝ) * (Nat.clog 2 (w779527 k R) : ℝ) * Real.log 2
      = (2 * k * R) * ((Nat.clog 2 (w779527 k R) : ℝ) * Real.log 2) := by rw [w999074]; ring
    _ ≤ (2 * k * R) * ((1 + Real.log (2 * k + 1) / Real.log 2) * Real.log (2 * R)) :=
        mul_le_mul_of_nonneg_left (hc.trans w455866) (by positivity)
    _ = 2 * k * (1 + Real.log (2 * k + 1) / Real.log 2) * R * Real.log (2 * R) := by ring

end w134787

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w894836 (k H : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : h.w555175 k), E.H ≤ H → E.w932892 (0, 1) → ∀ R : ℕ, 1 ≤ R →
    (∀ v, w904492.w327685 (E.z v) R) →
      h.v319926 (E.v892529 (0, 1)) ≤ -h.w445346 (w528054 h E E.z R) + C * R * Real.log (2 * R) := by
  refine ⟨2 * k * (1 + Real.log (2 * k + 1) / Real.log 2), ?_, fun E _ h₀ R hR hz => ?_⟩
  · have w667311 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hlk : 0 ≤ Real.log (2 * (k : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hq := div_nonneg hlk w667311.le
    exact mul_nonneg (by linarith) (by linarith)
  · have hsum := w134787.w839060 h E h₀ R hz
    have w431676 := w569962.w043402.w819496 (w134787.w509369 h E R hz)
    have hm := w134787.w716618 k R hR
    rw [hsum] at w431676
    linarith

end w920300.v493898.w704916
