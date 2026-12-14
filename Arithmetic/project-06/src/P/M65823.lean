import P.M80254
import P.M63155
import P.M31947
import P.M96261
import P.M44398
import P.M87809

namespace w439130.w660845.w517469
open NumberField Polynomial w357961 w439130.D v896959 w906888
open w439130.D.v697191 w439130.D.w991617 w439130.D.w502946

def w080843 (a N : ℕ) : ℕ := (w316588 a N 0 + 1) * (64 * (a + N + 2) ^ 8)

theorem w806933 (a N : ℕ) :
    2 + N + (a + 1) * (N + 1) * (N * (a * (N - 1)) + 4) ≤ w080843 a N ∧
      w316588 a N 0 * (2 + N + (a + 1) * (N + 1) * (N * (a * (N - 1)) + 4)) +
        (N * (a * (N - 1)) + 3) ≤ w080843 a N := by
  set s := a + N + 2 with hs
  have w344415 : 2 ≤ s := by omega
  have hD : N * (a * (N - 1)) ≤ s ^ 3 := by
    calc N * (a * (N - 1)) ≤ s * (s * s) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      _ = s ^ 3 := by ring
  have w376869 : 8 ≤ s ^ 3 :=
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ s ^ 3 := Nat.pow_le_pow_left w344415 3
  have hab : (a + 1) * (N + 1) ≤ s ^ 2 :=
    calc (a + 1) * (N + 1) ≤ s * s := Nat.mul_le_mul (by omega) (by omega)
      _ = s ^ 2 := by ring
  have w329684 : s ^ 3 ≤ s ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have w849395 : s ^ 5 ≤ s ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have w696009 : s ≤ s ^ 5 := Nat.le_self_pow (by norm_num) s
  have hQ : 2 + N + (a + 1) * (N + 1) * (N * (a * (N - 1)) + 4) ≤ 64 * s ^ 8 := by
    have h1 : (a + 1) * (N + 1) * (N * (a * (N - 1)) + 4) ≤ s ^ 2 * (2 * s ^ 3) :=
      Nat.mul_le_mul hab (by omega)
    have h2 : s ^ 2 * (2 * s ^ 3) = 2 * s ^ 5 := by ring
    omega
  have hc : w080843 a N = (w316588 a N 0 + 1) * (64 * s ^ 8) := rfl
  rw [hc]
  refine ⟨hQ.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)), ?_⟩
  calc w316588 a N 0 * (2 + N + (a + 1) * (N + 1) * (N * (a * (N - 1)) + 4)) +
        (N * (a * (N - 1)) + 3) ≤ w316588 a N 0 * (64 * s ^ 8) + 64 * s ^ 8 :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hQ) (by omega)
    _ = (w316588 a N 0 + 1) * (64 * s ^ 8) := by ring

theorem w797462 : w735129 w080843 := by
  intro a N F _ _ G α β lam Λ hD hΛ s t hst
  classical
  set X := w255201 G α β lam + w697787 F with w836095
  set D := N * (a * (N - 1)) with w134855
  have w110546 : 1 ≤ Module.finrank ℚ F := Module.finrank_pos
  have w152520 := w340527 G α β lam
  have hfe := w936368 (F := F)
  have w172275 := w602543 (F := F)
  have hX1 : 1 ≤ X := by linarith
  have w966046 : 0 ≤ X := by linarith
  have w714531 : 0 ≤ Real.log (Module.finrank ℚ F) := Real.log_natCast_nonneg _
  obtain ⟨hc1, w009678⟩ := w806933 a N
  set cr := w316588 a N 0 with w652731
  set Q := 2 + N + (a + 1) * (N + 1) * (D + 4) with w880091
  have w077742 : (Q : ℝ) ≤ w080843 a N := by exact_mod_cast hc1
  have w825319 : (cr : ℝ) * Q + (D + 3) ≤ w080843 a N := by exact_mod_cast w009678
  have w362347 : (0 : ℝ) ≤ cr := Nat.cast_nonneg _
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have w595136 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have w437587 : 0 ≤ Λ := by rw [hΛ]; positivity
  have w203211 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have w588376 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  by_cases w846707 : t = 0
  · left
    rw [w846707, w699923]
    exact w437587
  have w594103 := v697191.w560924 hD.form
  have w647932 := w253874 hD
  obtain ⟨j, w061180, w226671, w192477⟩ := w083346 t⁻¹
    (MvPolynomial.aeval (![Polynomial.X, 1] : Fin 2 → F[X]) (v163401 G (derivative G))) (w583992 w594103 w647932)
  have w185804 : j ≤ Module.finrank ℚ F + D := w061180.trans (Nat.add_le_add_left (w496658 w594103) _)
  have w827809 : MvPolynomial.eval ![-(j : F), 1] (v163401 G (derivative G)) ≠ 0 := by
    rwa [w450815] at w226671
  have hℓ := w671482 w110546 w185804
  set ℓ : ℝ := 1 + Real.log (Module.finrank ℚ F) + D with w832117
  have w122429 : 0 ≤ ℓ := by positivity
  have w565716 : ℓ ≤ (1 + D) * X := by
    have : (D : ℝ) ≤ D * X := le_mul_of_one_le_right hD0 hX1
    linarith
  obtain ⟨φ⟩ : Nonempty (F →+* ℂ) :=
    Fintype.card_pos_iff.1 (by rw [Embeddings.card]; exact Module.finrank_pos)
  have hu0 : t⁻¹ + (j : F) ≠ 0 := by
    intro h0
    have h := w192477 (InfinitePlace.mk φ)
    rw [h0, ← (InfinitePlace.mk φ).norm_embedding_eq, map_zero, norm_zero] at h
    norm_num at h
  have w268762 : 1 + (j : F) * t ≠ 0 := by
    have e : 1 + (j : F) * t = t * (t⁻¹ + j) := by rw [mul_add, mul_inv_cancel₀ w846707]; ring
    rw [e]
    exact mul_ne_zero w846707 hu0
  have w276472 : t / (1 + (j : F) * t) = (t⁻¹ + (j : F))⁻¹ := by
    rw [show t⁻¹ + (j : F) = (1 + (j : F) * t) / t by rw [eq_div_iff w846707, add_mul, inv_mul_cancel₀ w846707],
      inv_div]
  have hw' : ∀ w : InfinitePlace F, w (t / (1 + (j : F) * t)) ≤ 2 := by
    intro w
    have h := w192477 w
    rw [w276472, ← w.norm_embedding_eq, map_inv₀, norm_inv, w.norm_embedding_eq]
    calc (w (t⁻¹ + (j : F)))⁻¹ ≤ (1 / 2)⁻¹ := inv_anti₀ (by norm_num) h
      _ = 2 := by norm_num
  have w774704 : w351061.ht t ≤ w351061.ht (t / (1 + (j : F) * t)) + Real.log 2 + Real.log (1 + j) := by
    rw [w276472, (w439130.F.w872210 F (t⁻¹ + (j : F))).2.2.1]
    have h := w120150 (t⁻¹ + (j : F)) j
    rwa [add_sub_cancel_right, (w439130.F.w872210 F t).2.2.1] at h
  obtain ⟨m, hm0, hml, w312585, w668885, w225169, w185832⟩ := w652352 w823639 G α β lam
  have hB0 : 0 ≤ w255201 G α β lam + 2 * w697787 F := by linarith
  obtain ⟨w452882, α₁, β₁, w359168, w387192, w736285, w196031, w075897, w826361, w225469, w480332, w514489⟩ :=
    w706114 hD hm0 hB0 w122429 hml w312585 w668885 w225169 w185832 j hℓ
  obtain ⟨M, w357003⟩ : ∃ M : ℝ, M = (a + 1) * (N + 1) * (1 + (w255201 G α β lam + 2 * w697787 F) + ℓ) :=
    ⟨_, rfl⟩
  rw [← w357003] at w075897 w826361 w225469 w480332 w514489
  have w754126 : M ≤ (a + 1) * (N + 1) * (D + 4) * X := by
    have h1 : 1 + (w255201 G α β lam + 2 * w697787 F) + ℓ ≤ (D + 4) * X := by linarith
    have h2 : (0 : ℝ) ≤ (a + 1) * (N + 1) := by positivity
    calc M = (a + 1) * (N + 1) * (1 + (w255201 G α β lam + 2 * w697787 F) + ℓ) := w357003
      _ ≤ (a + 1) * (N + 1) * ((D + 4) * X) := mul_le_mul_of_nonneg_left h1 h2
      _ = (a + 1) * (N + 1) * (D + 4) * X := by ring
  have w646646 : 0 ≤ M := by rw [w357003]; positivity
  have w216735 : ((a + 1) * (N + 1) * (D + 4) : ℝ) * X ≤ Λ := by
    rw [hΛ]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ w077742) w966046
    rw [w880091]
    push_cast
    linarith
  have w155203 : M ≤ Λ := w754126.trans w216735
  have w118301 : (m : F) ≠ 0 := by exact_mod_cast hm0
  have w870431 : v163401 (w569867 w452882) (derivative (w569867 w452882)) =
      w702063 (m : F) (j : F) (v163401 G (derivative G)) := by
    rw [w387192]
    exact w160341 hD.form.monic _ _
  have w254759 : MvPolynomial.eval ![0, 1] (v163401 (w569867 w452882) (derivative (w569867 w452882))) ≠ 0 := by
    rw [w870431, w393570, show (m : F) * (0 - (j : F) * 1) = (m : F) * -(j : F) by ring,
      w119904 w594103]
    exact mul_ne_zero (pow_ne_zero _ w118301) w827809
  have w573381 : ![(m : F) * (1 - (j : F) * (t / (1 + (j : F) * t))), (m : F) * (t / (1 + (j : F) * t))] =
      ![(m : F) / (1 + (j : F) * t) * 1, (m : F) / (1 + (j : F) * t) * t] := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      field_simp
      ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp
  have w113279 : MvPolynomial.eval ![1, t / (1 + (j : F) * t)] (v163401 (w569867 w452882) (derivative (w569867 w452882))) =
      ((m : F) / (1 + (j : F) * t)) ^ (N * (a * (N - 1))) * MvPolynomial.eval ![1, t] (v163401 G (derivative G)) := by
    rw [w870431, w393570, w573381, w119904 w594103]
  have w167635 : (w569867 w452882).eval₂ (MvPolynomial.eval ![1, t / (1 + (j : F) * t)])
      (((m : F) / (1 + (j : F) * t)) ^ a * s) = 0 := by
    rw [w387192, w233419 hD.form (m : F) (j : F) s t w268762, hst, mul_zero]
  by_cases hz : MvPolynomial.eval ![1, t] (v163401 G (derivative G)) = 0
  · left
    have hz' : MvPolynomial.eval ![1, t / (1 + (j : F) * t)]
        (v163401 (w569867 w452882) (derivative (w569867 w452882))) = 0 := by
      rw [w113279, hz, mul_zero]
    have w432456 := w924048 w172623 rfl w736285 (L := M + N) (by linarith)
      (fun i e => (w075897 i e).trans (by linarith)) w826361 w254759 hz' hw'
    have w865262 : (w316588 a N (Module.finrank ℚ F) : ℝ) = cr := rfl
    rw [w865262] at w432456
    have hL : 1 + M + N ≤ (Q : ℝ) * X := by
      rw [w880091]
      push_cast
      have : (N : ℝ) ≤ N * X := le_mul_of_one_le_right w595136 hX1
      linarith
    have h1 : (cr : ℝ) * (1 + (M + N)) ≤ cr * (Q * X) := by
      rw [← add_assoc]
      exact mul_le_mul_of_nonneg_left hL w362347
    have h2 : ((cr : ℝ) * Q + (D + 3)) * X ≤ Λ := by
      rw [hΛ]
      exact mul_le_mul_of_nonneg_right w825319 w966046
    have h3 : 2 + ℓ ≤ (D + 3) * X := by linarith
    linarith
  · right
    refine ⟨w452882, α₁, β₁, w359168, ((m : F) / (1 + (j : F) * t)) ^ a * s, t / (1 + (j : F) * t),
      { nonneg := w437587, form := w736285, size := fun i e => (w075897 i e).trans w155203, lead := w254759, data := w196031,
        small := ⟨w225469.trans w155203, w480332.trans w155203, fun e => (w514489 e).trans w155203⟩ }, ?_, w167635, ?_, hw'⟩
    · rw [w113279]
      exact mul_ne_zero (pow_ne_zero _ (div_ne_zero w118301 w268762)) hz
    · have w129514 : (0 : ℝ) ≤ cr * Q := by positivity
      have h1 : (D + 3 : ℝ) ≤ w080843 a      N := by linarith
      have h2 : (D + 3 : ℝ) * X ≤ Λ := by
        rw [hΛ]
        exact mul_le_mul_of_nonneg_right h1  w966046
      have h3 : Real.log 2 + Real.log (1 +   j) ≤ (D + 3) * X := by linarith
      linarith

end w439130.w660845.w517469
