module

public import P.M45919
public import P.M89881
public import P.M79521
public import P.M48806
public import P.M78089
public import P.M44989
public import P.M19127
public import P.M87874
public import P.M80787
public import P.M68111

@[expose] public section

noncomputable section

namespace w920300.w403676

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466

namespace w978382

theorem w441351 {H : ℕ} (hH : 1 ≤ H) :
    Real.log (4 * H) ≤ 2 * Real.log (2 * H) := by
  have w837062 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  rw [← Real.log_rpow (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  push_cast
  nlinarith

theorem w362747 {H : ℕ} (hH : 1 ≤ H) (n : ℕ) :
    Real.log (((4 * H) ^ n : ℕ) : ℝ) ≤ n * (2 * Real.log (2 * H)) := by
  rw [Nat.cast_pow, Real.log_pow]
  push_cast
  exact mul_le_mul_of_nonneg_left (w441351 hH) (Nat.cast_nonneg n)

theorem w651316 : ∃ C : ℝ, ∀ (A : v746865) (d : v622112 A) (k : ℕ) (node : Fin k → ℤ) (H b : ℕ)
    (U w070701 : Fin k → Fin (2 * b) → A.M.Sub Unit),
    Function.Injective node → 1 ≤ H → (∀ v, |node v| ≤ H) → 1 ≤ b →
    (∀ v, Monotone (U v)) → (∀ v, Monotone (w070701 v)) → (∀ v m, w070701 v m ≤ U v m) →
    (∀ v m, A.v968609 (U v m)) → (∀ v m, A.v968609 (w070701 v m)) →
      |w760293 node d b (w477984 U) - w760293 node d b (w477984 w070701)| ≤
        (w322504.w553964 (w477984 U) - w322504.w553964 (w477984 w070701)) * (C * k * b * Real.log (2 * H)) +
          C * w894435 (6 * k * b) := by
  refine ⟨40, ?_⟩
  intro A d k node H b U w070701 hinj hH hn _hb hU hU'' hle hW w641503
  classical
  have w211296 : A.v968609 (w477984 U) := v746865.w929122 fun v => v746865.w739496 fun m => hW v m
  have w261205 : A.v968609 (w477984 w070701) := v746865.w929122 fun v => v746865.w739496 fun m => w641503 v m
  have w525143 : w477984 w070701 ≤ w477984 U := v747052.Sub.v571246 fun v => w904492.w096462 fun m => hle v m
  obtain ⟨w161318, w433252⟩ := w644649 node hinj b hU
  obtain ⟨w742040, w681942⟩ := w644649 node hinj b hU''
  have w492421 : A.v968609 (pull node b (w477984 U)) := v746865.w258868 _ w211296
  have w138679 : A.v968609 (pull node b (w477984 w070701)) := v746865.w258868 _ w261205
  have w945697 : pull node b (w477984 w070701) ≤ pull node b (w477984 U) := v747052.Sub.v698166 _ w525143
  have w003307 : w027489 (w837720 ℚ (w497977 node b)) (((4 * H) ^ (20 * k * b) : ℕ) : ℝ) := by
    intro x y
    have h := w800887 node hH hn b x y
    simp only [w837720, Matrix.map_apply, Rat.cast_intCast]
    exact_mod_cast h
  have w690640 : w027489 (w837720 ℚ (w229600 node b)) (((4 * H) ^ (6 * k * b) : ℕ) : ℝ) := by
    intro x y
    have h := w345197 node hH hn b x y
    simp only [w837720, Matrix.map_apply, Rat.cast_intCast]
    exact_mod_cast h
  have w365019 : 1 ≤ (4 * H) ^ (20 * k * b) := Nat.one_le_pow _ _ (by omega)
  have w517109 : 1 ≤ (4 * H) ^ (6 * k * b) := Nat.one_le_pow _ _ (by omega)
  have w678116 := w883580.w284324 d w211296 w261205 w525143 (w497977 node b) (w200525 node hinj b) w365019 w003307
  have w181777 := w883580.w284324 d w492421 w138679 w945697 (w229600 node b) (w534267 node hinj b) w517109 w690640
  have w370917 : v746865.w373349 (w497977 node b) (w477984 U) = pull node b (w477984 U) := w161318
  have w446281 : v746865.w373349 (w497977 node b) (w477984 w070701) = pull node b (w477984 w070701) := w742040
  have w769206 : v746865.w373349 (w229600 node b) (pull node b (w477984 U)) = w477984 U := w433252
  have w609543 : v746865.w373349 (w229600 node b) (pull node b (w477984 w070701)) = w477984 w070701 := w681942
  rw [w370917, w446281] at w678116
  rw [w769206, w609543] at w181777
  have w062254 : w322504.w553964 (pull node b (w477984 U)) = w322504.w553964 (w477984 U) := by
    rw [← w773256.w270266 (w534267 node hinj b), w769206]
  have w962506 : w322504.w553964 (pull node b (w477984 w070701)) = w322504.w553964 (w477984 w070701) := by
    rw [← w773256.w270266 (w534267 node hinj b), w609543]
  rw [w062254, w962506] at w181777
  have hcard : Fintype.card (Fin (2 * b) × Fin k) + 2 * Fintype.card (Fin (2 * b) × Fin k) = 6 * k * b := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  rw [hcard] at w678116 w181777
  have hD : 0 ≤ w322504.w553964 (w477984 U) - w322504.w553964 (w477984 w070701) := sub_nonneg.2 (w322504.w168669 w525143)
  have hM : 0 ≤ w894435 (6 * k * b) := w075866 _
  have hL : 0 ≤ Real.log (2 * H) := by
    have : (1 : ℝ) ≤ 2 * H := by
      have : (1 : ℝ) ≤ H := by exact_mod_cast hH
      linarith
    exact Real.log_nonneg this
  have w794754 := w362747 hH (20 * k * b)
  have w864910 := w362747 hH (6 * k * b)
  have w777486 : (0 : ℝ) ≤ (k : ℝ) * b := by positivity
  have w858668 : (w322504.w553964 (w477984 U) - w322504.w553964 (w477984 w070701)) * Real.log (((4 * H) ^ (20 * k * b) : ℕ) : ℝ) ≤
      (w322504.w553964 (w477984 U) - w322504.w553964 (w477984 w070701)) * (40 * k * b * Real.log (2 * H)) := by
    refine mul_le_mul_of_nonneg_left (w794754.trans_eq ?_) hD
    push_cast
    ring
  have w067630 : (w322504.w553964 (w477984 U) - w322504.w553964 (w477984 w070701)) * Real.log (((4 * H) ^ (6 * k * b) : ℕ) : ℝ) ≤
      (w322504.w553964 (w477984 U) - w322504.w553964 (w477984 w070701)) * (40 * k * b * Real.log (2 * H)) := by
    refine mul_le_mul_of_nonneg_left (w864910.trans ?_) hD
    push_cast
    nlinarith [mul_nonneg w777486 hL]
  unfold w760293
  rw [abs_le]
  constructor <;> nlinarith

end w978382

end w920300.w403676
