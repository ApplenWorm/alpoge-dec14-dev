module

public import P.M09698
public import P.M17259
public import P.M72963
public import P.M06170
public import P.M53532

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter.w206047

theorem w768988 (hH : w416668) (c' : ℕ) : ∃ C c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519),
    w579524 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ),
      w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795 →
    ∀ w223642 : ℝ, 1 ≤ w223642 → Real.log w223642 ≤ Θ ^ 2 →
    ∃ (sc' : w816080) (g' : w566519) (k : Fin (m + 1) → ℕ),
      w579524 c' sc' g' ∧ sc'.ω = sc.ω ∧ sc'.T = sc.T ∧ sc'.G = sc.G ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧
      4 * w223642 * sc.T ^ 20 ≤ (2 : ℝ) ^ sc'.n ∧ g'.β = 10 * ϖ ∧
      2 * (1 - 3 / sc.T) ≤ Real.exp (g'.K * g'.η) ∧ Real.exp (g'.K * g'.η) ≤ 2 * (1 - 1 / sc.T) ∧
      (∀ i, sc'.n ≤ k i) ∧ w518834 ((g'.β * sc'.T) ^ c') (fun i => 2 ^ k i) ∧
      (∀ i, w223642 * (g'.β * sc'.T) ^ c' ≤ (2 : ℝ) ^ k i) ∧
      (∀ i, sc'.Y ^ sc'.n * (g'.β * sc'.T) ^ (c' * (sc'.n + 1)) ≤ (2 : ℝ) ^ k i) ∧
      (∀ i, Real.log ((2 : ℝ) ^ k i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) ∧
      ((fun μ => ∑ j ∈ Finset.range g'.K, (g'.w158275 j).indicator 1 μ) =
        (Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η))).indicator fun _ => (1 : ℝ≥0)) ∧
      Nonempty (∀ i, w.w514595 sc' (2 ^ k i) (w883580.Cone.w398937 sc'.n ((Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η))).indicator fun _ => (1 : ℝ≥0)))) := by
  obtain ⟨cF, hF⟩ := w883580.w251056 hH
  refine ⟨0, 1000 * (2 * (3 + cF + 5 * c') + 3) + 40 * ((c' + 22) * (cF + 1)), ?_⟩
  have hX1 : (c' + 22) * cF ≤ (c' + 22) * (cF + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  have hX2 : c' + 22 ≤ (c' + 22) * (cF + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have w536415 : 1000 * (2 * (3 + cF + 5 * c') + 3) ≤
      1000 * (2 * (3 + cF + 5 * c') + 3) + 40 * ((c' + 22) * (cF + 1)) := Nat.le_add_right _ _
  have hcF : (c' + 21 + 1) * cF ≤ 1000 * (2 * (3 + cF + 5 * c') + 3) + 40 * ((c' + 22) * (cF + 1)) := by
    have : (c' + 21 + 1) * cF = (c' + 22) * cF := rfl
    omega
  have w366475 : 40 * (c' + 22) ≤ 1000 * (2 * (3 + cF + 5 * c') + 3) + 40 * ((c' + 22) * (cF + 1)) := by
    omega
  generalize 1000 * (2 * (3 + cF + 5 * c') + 3) + 40 * ((c' + 22) * (cF + 1)) = c at w536415 hcF w366475 ⊢
  have w701954 : (c' + 20 + 1) * 20 ≤ c := by linarith only [w366475]
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl w202795 hS w223642 hR1 w726387
  obtain ⟨⟨⟨he, w665466⟩, -, w491383, w874779, hlo, hΛ, w378106, w223238, w594193⟩, w619423, w927028, w282965⟩ := hE
  have w879478 : 100 ≤ sc.T := sc.w487912
  have w404670 : 0 < sc.T := lt_of_lt_of_le (by norm_num) w879478
  have w857782 : 1 ≤ sc.T := le_trans (by norm_num) w879478
  have w285456 : 100 ≤ Θ := hS.w076532
  have w423507 : 0 ≤ Θ := by linarith only [w285456]
  have w814361 : 0 < g.β := g.w751549
  have w137334 : 100 ≤ g.β :=
    calc (100 : ℝ) ≤ sc.T := w879478
      _ ≤ sc.T ^ c := le_self_pow₀ w857782 (by omega)
      _ ≤ g.β := w874779
  have hP1 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left w404670.le (by linarith only [w137334])
  have hP0 : 0 < g.β * sc.T := mul_pos w814361 w404670
  obtain ⟨p, hp⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.w654244]; norm_num)
  have w726002 : sc.lo ≤ sc.Y := (sc.w694196 p hp).1.trans (sc.w694196 p hp).2
  have w206306 : 1 ≤ sc.lo := (one_le_pow₀ (w857782.trans hP1)).trans hlo
  have w722820 : 1 ≤ sc.Y := w206306.trans w726002
  have w692140 : 0 ≤ Real.log sc.Y := Real.log_nonneg w722820
  have w146394 : Real.log sc.Y ≤ Θ := hS.w767261
  have w569273 : 0 ≤ Real.log (g.β * sc.T) := Real.log_nonneg (w857782.trans hP1)
  have w916902 : (c : ℝ) * Real.log (g.β * sc.T) ≤ Θ := by
    rw [← Real.log_pow]
    exact (Real.log_le_log (pow_pos hP0 c) (hlo.trans w726002)).trans w146394
  have hcR : (40 : ℝ) * ((c' : ℝ) + 22) ≤ c := by exact_mod_cast w366475
  have w757490 : ((c' : ℝ) + 22) * Real.log (g.β * sc.T) ≤ Θ :=
    (mul_le_mul_of_nonneg_right (by linarith only [hcR, (Nat.cast_nonneg c' : (0 : ℝ) ≤ c')]) w569273).trans w916902
  have w154330 : Real.log sc.T ≤ Real.log (g.β * sc.T) := Real.log_le_log w404670 hP1
  have w938711 : 20 * Real.log sc.T ≤ Θ := by
    have : 20 * Real.log (g.β * sc.T) ≤ ((c' : ℝ) + 22) * Real.log (g.β * sc.T) :=
      mul_le_mul_of_nonneg_right (by linarith only [(Nat.cast_nonneg c' : (0 : ℝ) ≤ c')]) w569273
    linarith only [this, w154330, w757490]
  have hi₀ : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (Nat.le_add_right i₀ w202795).trans hS.w242219
  have w458178 := g.w890138
  have w603626 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by positivity)
  have w865228 : Real.exp (i₀ * g.η) ≤ sc.T :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hi₀ w458178.le)).trans w491383
  set β' : ℝ := 10 * (ϖ : ℝ) with hβ'
  have w879328 : β' = 4 * (g.β * Real.exp (i₀ * g.η)) := by rw [hβ', hS.w631386]; ring
  have w539044 : 4 * g.β ≤ β' := by rw [w879328]; nlinarith only [w603626, w814361]
  have w348136 : β' ≤ 4 * g.β * sc.T := by rw [w879328]; nlinarith only [w865228, w814361]
  have w512833 : 0 < β' := by linarith only [w539044, w814361]
  have w400518 : β'⁻¹ ≤ sc.τ := (inv_anti₀ w814361 (by linarith only [w539044, w814361])).trans w665466
  let g' : w566519 := w477810 β' sc.T w512833 w879478
  have w345549 : Real.exp (g'.K * g'.η) = 2 * (1 - 2 / sc.T) := w948889 β' sc.T w512833 w879478
  have w274783 : (g'.K : ℝ) ≤ sc.T := Nat.floor_le w404670.le
  have w791868 : 0 < 2 / sc.T := div_pos two_pos w404670
  have w811084 : Real.exp (g'.K * g'.η) ≤ sc.T := by rw [w345549]; linarith only [w791868, w879478]
  have w221876 : 0 < w223642 := by linarith only [hR1]
  have hX : 1 ≤ 4 * w223642 * sc.T ^ 20 := by
    have : 1 ≤ sc.T ^ 20 := one_le_pow₀ w857782
    nlinarith only [this, hR1]
  set n' := v436608 (4 * w223642 * sc.T ^ 20) with w938346
  have w971728 : 1 ≤ n' := w819539 _
  have hsq : 100 * Θ ≤ Θ ^ 2 := by
    have := mul_le_mul_of_nonneg_right w285456 w423507; linarith only [this]
  have w143865 : (0 : ℝ) ≤ n' := Nat.cast_nonneg _
  have hn' : (n' : ℝ) ≤ 2 * Θ ^ 2 := by
    have h := Real.log_le_log (by positivity) (w469258 hX)
    rw [Real.log_pow, show 4 * (4 * w223642 * sc.T ^ 20) = 2 ^ 4 * w223642 * sc.T ^ 20 by ring,
      Real.log_mul (mul_pos (by norm_num) w221876).ne' (pow_pos w404670 20).ne',
      Real.log_mul (by norm_num) w221876.ne', Real.log_pow, Real.log_pow] at h
    push_cast at h
    have w667311 := Real.log_two_gt_d9
    have w437485 := Real.log_two_lt_d9
    have h1 : (n' : ℝ) * 0.69 ≤ n' * Real.log 2 := mul_le_mul_of_nonneg_left (by linarith only [w667311]) w143865
    linarith only [h, h1, w437485, w726387, w938711, hsq, w285456]
  have hB := w319290 (M := 3 + cF + 5 * c') (by linarith only [w285456] : (2 : ℝ) ≤ Θ) w536415 hS.w241964
  push_cast at hB
  have w904562 : (0 : ℝ) ≤ cF := Nat.cast_nonneg _
  have w911698 : (0 : ℝ) ≤ c' := Nat.cast_nonneg _
  have w852462 : 0 ≤ Θ ^ 3 := pow_nonneg w423507 3
  have w053808 : 2 * Θ ^ 3 ≤ 2 * ((3 : ℝ) + cF + 5 * c') * Θ ^ 3 := by
    linarith only [mul_nonneg w904562 w852462, mul_nonneg w911698 w852462, w852462]
  have w414016 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have w771797 : (n' : ℝ) * Real.log sc.Y ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : (n' : ℝ) * Real.log sc.Y ≤ 2 * Θ ^ 2 * Θ := mul_le_mul hn' w146394 w692140 (by positivity)
    linarith only [this, w053808, hB]
  have w515259 : 0 < sc.T ^ (c' + 20) := pow_pos w404670 _
  have w917695 : sc.T ^ (c' + 20) ≤ sc.T ^ c := pow_le_pow_right₀ w857782 (by omega)
  have w133590 : (sc.T ^ (c' + 20))⁻¹ ≤ 1 / sc.T := by
    rw [one_div]; exact inv_anti₀ w404670 (le_self_pow₀ w857782 (by omega))
  have hτ_le : sc.τ ≤ ((sc.T ^ (c' + 20))⁻¹ / sc.T) ^ 4 :=
    sc.w840497.trans (pow_le_pow_left₀ (div_nonneg sc.w126749.le w404670.le)
      (div_le_div_of_nonneg_right (he.trans (inv_anti₀ w515259 w917695)) w404670.le) 4)
  have w417284 : 1 ≤ sc.G := w857782.trans sc.w935568
  have w736210 : 0 < sc.G := by linarith only [w417284]
  have w964179 : (sc.G / (sc.T ^ (c' + 20))⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rw [div_inv_eq_mul]
    calc (sc.G * sc.T ^ (c' + 20)) ^ 20 ≤ (sc.G * sc.G ^ (c' + 20)) ^ 20 :=
          pow_le_pow_left₀ (mul_nonneg w736210.le w515259.le)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w404670.le sc.w935568 _) w736210.le) 20
      _ = sc.G ^ ((c' + 20 + 1) * 20) := by rw [← pow_succ', ← pow_mul]
      _ ≤ sc.G ^ c := pow_le_pow_right₀ w417284 w701954
      _ ≤ sc.ω.Λ := w927028
  let sc' : w816080 :=
    { ω := sc.ω, n := n', T := sc.T, e := (sc.T ^ (c' + 20))⁻¹, τ := sc.τ, G := sc.G, lo := sc.lo,
      Y := sc.Y, w694196 := sc.w694196, w098468 := w971728, w746105 := w771797.trans w414016, w487912 := sc.w487912,
      w935568 := sc.w935568, w126749 := inv_pos.2 w515259, w174030 := w133590, w282656 := sc.w282656, w840497 := hτ_le,
      w659948 := w964179 }
  have w359747 : ∀ (d : ℕ) (T₁ : ℝ), sc.T ≤ T₁ → T₁ ^ d ≤ sc.T ^ c → (β' * T₁) ^ d ≤ (g.β * sc.T) ^ c →
      w386538 d sc' g' T₁ := by
    intro d T₁ w232907 w416322 w675720
    have w756163 : 0 < T₁ := by linarith only [w232907, w404670]
    refine ⟨w274783.trans w232907, w811084.trans w232907, w416322.trans (w874779.trans (show g.β ≤ β' by linarith only [w539044, w814361])),
      w675720.trans hlo, w675720.trans hΛ, w378106, fun q hq => ⟨(w223238 q hq).1, (w223238 q hq).2.trans ?_⟩, w594193⟩
    exact mul_le_mul_of_nonneg_left (by linarith only [inv_anti₀ (pow_pos w756163 d) w416322]) (Nat.cast_nonneg _)
  have w383824 : β' * sc.T ≤ (g.β * sc.T) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right w348136 w404670.le
    have h4 : 4 * (g.β * sc.T ^ 2) ≤ g.β * (g.β * sc.T ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith only [w137334]) (mul_nonneg w814361.le (sq_nonneg _))
    linarith only [h1, h4]
  have w533539 : (β' * sc.T) ^ c' ≤ (g.β * sc.T) ^ c := by
    calc (β' * sc.T) ^ c' ≤ ((g.β * sc.T) ^ 2) ^ c' :=
          pow_le_pow_left₀ (mul_pos w512833 w404670).le w383824 c'
      _ = (g.β * sc.T) ^ (2 * c') := by rw [← pow_mul]
      _ ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ (w857782.trans hP1) (by omega)
  have w369559 : (sc.T ^ (c' + 20))⁻¹ ≤ sc.T ^ (-20 : ℝ) := by
    rw [Real.rpow_neg w404670.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_anti₀ (pow_pos w404670 _) (pow_le_pow_right₀ w857782 (by omega))
  have w556666 : w579524 c' sc' g' :=
    ⟨⟨⟨inv_anti₀ (pow_pos w404670 _) (pow_le_pow_right₀ w857782 (by omega)), w400518⟩,
      w359747 c' sc.T le_rfl (pow_le_pow_right₀ w857782 (by omega)) w533539⟩,
      w533539.trans w619423, (pow_le_pow_right₀ w417284 (by omega)).trans w927028, ⟨w282965.1, w771797, w369559⟩⟩
  have w506205 : 1 ≤ β' * sc.T := one_le_mul_of_one_le_of_one_le (by linarith only [w539044, w137334]) w857782
  have hTT' : sc.T ≤ sc.T ^ (c' + 20) := le_self_pow₀ w857782 (by omega)
  set Q : ℝ := (g.β * sc.T) ^ (c' + 21 + 1) with w880091
  have w146387 : 1 ≤ Q := one_le_pow₀ (w857782.trans hP1)
  have w677390 : β' * sc.T ^ (c' + 20) ≤ Q := by
    have e2 : 4 * sc.T ^ (c' + 21) ≤ sc.T ^ (c' + 21 + 1) := by
      rw [pow_succ sc.T (c' + 21)]; nlinarith only [pow_pos w404670 (c' + 21), w879478]
    have w794384 : g.β ≤ g.β ^ (c' + 21 + 1) := le_self_pow₀ (by linarith only [w137334]) (by omega)
    calc β' * sc.T ^ (c' + 20) ≤ (4 * g.β * sc.T) * sc.T ^ (c' + 20) :=
          mul_le_mul_of_nonneg_right w348136 w515259.le
      _ = g.β * (4 * sc.T ^ (c' + 21)) := by ring
      _ ≤ g.β ^ (c' + 21 + 1) * sc.T ^ (c' + 21 + 1) :=
          mul_le_mul w794384 e2 (mul_nonneg (by norm_num) (pow_pos w404670 _).le) (pow_pos w814361 _).le
      _ = Q := by rw [w880091, mul_pow]
  have w754603 : β' * sc.T ≤ Q := (mul_le_mul_of_nonneg_left hTT' w512833.le).trans w677390
  have w237152 : (sc.T ^ (c' + 20)) ^ cF ≤ sc.T ^ c := by
    rw [← pow_mul]; exact pow_le_pow_right₀ w857782 (le_trans (Nat.mul_le_mul_right cF (by omega)) hcF)
  have w431139 : (β' * sc.T ^ (c' + 20)) ^ cF ≤ (g.β * sc.T) ^ c := by
    calc (β' * sc.T ^ (c' + 20)) ^ cF ≤ Q ^ cF := pow_le_pow_left₀ (mul_pos w512833 w515259).le w677390 cF
      _ = (g.β * sc.T) ^ ((c' + 21 + 1) * cF) := by rw [w880091, ← pow_mul]
      _ ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ (w857782.trans hP1) hcF
  set K0 : ℝ := (β' * sc.T) ^ c' with w950928
  have w490269 : 1 ≤ K0 := one_le_pow₀ w506205
  set E : ℕ := cF + c' * (n' + 2) with w730890
  have w515559 : 1 ≤ sc.Y ^ n' := one_le_pow₀ w722820
  have w450902 : 1 ≤ Q ^ E := one_le_pow₀ w146387
  set A : ℝ := w223642 * sc.Y ^ n' * Q ^ E with w948971
  have hA1 : 1 ≤ A :=
    calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ A := mul_le_mul (mul_le_mul hR1 w515559 zero_le_one w221876.le) w450902 zero_le_one
          (mul_nonneg w221876.le (by linarith only [w515559]))
  have w671926 : 0 < A := by linarith only [hA1]
  have w015511 : ∀ x : ℝ, ∀ e : ℕ, 0 ≤ x → x ≤ Q → e ≤ E → x ^ e ≤ Q ^ E := fun x e hx hxQ he =>
    (pow_le_pow_left₀ hx hxQ e).trans (pow_le_pow_right₀ w146387 he)
  have w538395 : ∀ y : ℝ, y ≤ Q ^ E → sc.Y ^ n' * y ≤ A := fun y hy => by
    calc sc.Y ^ n' * y ≤ sc.Y ^ n' * Q ^ E := mul_le_mul_of_nonneg_left hy (by linarith only [w515559])
      _ ≤ w223642 * (sc.Y ^ n' * Q ^ E) := le_mul_of_one_le_left (mul_nonneg (by linarith only [w515559]) (by linarith only [w450902])) hR1
      _ = A := by rw [w948971, mul_assoc]
  set b : ℕ := n' + ⌈Real.logb 2 A⌉₊ with w860044
  have w477900 : A ≤ 2 ^ b := by
    have h := w521047 w671926 0
    simp only [pow_zero, one_mul, w188246, mul_zero, zero_add] at h
    exact h.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _))
  let k : Fin (m + 1) → ℕ := fun i => b + (m - (i : ℕ)) * w188246 K0 m
  have w051119 : ∀ i, (2 : ℝ) ^ b ≤ 2 ^ k i := fun i => pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)
  have w004267 : ∀ i, w223642 * (β' * sc.T) ^ c' ≤ (2 : ℝ) ^ k i := fun i => by
    have h1 : (β' * sc.T) ^ c' ≤ sc.Y ^ n' * Q ^ E :=
      (w015511 _ _ (mul_pos w512833 w404670).le w754603 ((Nat.le_mul_of_pos_right c' (by omega)).trans (Nat.le_add_left _ _))).trans
        (le_mul_of_one_le_left (by linarith only [w450902]) w515559)
    calc w223642 * (β' * sc.T) ^ c' ≤ w223642 * (sc.Y ^ n' * Q ^ E) := mul_le_mul_of_nonneg_left h1 w221876.le
      _ = A := by rw [w948971, mul_assoc]
      _ ≤ _ := w477900.trans (w051119 i)
  have w754179 : ∀ i, sc.Y ^ n' * (β' * sc.T) ^ (c' * (n' + 1)) ≤ (2 : ℝ) ^ k i := fun i =>
    (w538395 _ (w015511 _ _ (mul_pos w512833 w404670).le w754603
      ((Nat.mul_le_mul_left c' (by omega : n' + 1 ≤ n' + 2)).trans (Nat.le_add_left _ _)))).trans (w477900.trans (w051119 i))
  have w322614 : ∀ i, sc.Y ^ n' * (β' * sc.T ^ (c' + 20)) ^ cF ≤ (2 : ℝ) ^ k i := fun i =>
    (w538395 _ (w015511 _ _ (mul_pos w512833 w515259).le w677390 (Nat.le_add_right _ _))).trans (w477900.trans (w051119 i))
  have w119461 : Real.log Q ≤ Θ := by
    have : Real.log Q = ((c' : ℝ) + 22) * Real.log (g.β * sc.T) := by
      rw [w880091, Real.log_pow]; push_cast; ring
    rw [this]; exact w757490
  have w826553 : Real.log A ≤ Θ ^ 2 + n' * Θ + E * Θ := by
    have e : Real.log A = Real.log w223642 + n' * Real.log sc.Y + E * Real.log Q := by
      rw [w948971, Real.log_mul (mul_pos w221876 (pow_pos (by linarith only [w722820]) n')).ne' (pow_pos (by linarith only [w146387]) E).ne',
        Real.log_mul w221876.ne' (pow_pos (by linarith only [w722820]) n').ne', Real.log_pow, Real.log_pow]
    rw [e]
    have h1 : (n' : ℝ) * Real.log sc.Y ≤ n' * Θ := mul_le_mul_of_nonneg_left w146394 w143865
    have h2 : (E : ℝ) * Real.log Q ≤ E * Θ := mul_le_mul_of_nonneg_left w119461 (Nat.cast_nonneg _)
    linarith only [w726387, h1, h2]
  have w913212 : Real.log K0 ≤ c' * Θ := by
    rw [w950928, Real.log_pow]
    exact mul_le_mul_of_nonneg_left ((Real.log_le_log (mul_pos w512833 w404670) w754603).trans w119461) w911698
  have hm : (m : ℝ) ≤ Θ := by
    have : (m : ℝ) ≤ r := by exact_mod_cast hS.w340158
    linarith only [this, hS.r_le]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have w131366 : (E : ℝ) = cF + c' * (n' + 2) := by rw [w730890]; push_cast; ring
  have w134156 : 100 * Θ ^ 2 ≤ Θ ^ 3 := by
    have := mul_le_mul_of_nonneg_right w285456 (sq_nonneg Θ); linarith only [this]
  have w893703 : Θ ≤ Θ ^ 3 := by linarith only [hsq, w134156, w285456]
  have w538745 : Θ ^ 2 ≤ Θ ^ 3 := by linarith only [hsq, w134156, w285456]
  have w890963 : ∀ i, Real.log ((2 : ℝ) ^ k i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2 := by
    intro i
    have w667311 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have w327265 : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
    have hceil : ∀ x : ℝ, 1 ≤ x → (⌈Real.logb 2 x⌉₊ : ℝ) * Real.log 2 ≤ Real.log x + Real.log 2 := by
      intro x hx
      have h := (Nat.ceil_lt_add_one (Real.logb_nonneg (b := 2) (by norm_num) hx)).le
      calc (⌈Real.logb 2 x⌉₊ : ℝ) * Real.log 2 ≤ (Real.logb 2 x + 1) * Real.log 2 :=
            mul_le_mul_of_nonneg_right h w667311.le
        _ = Real.log x + Real.log 2 := by rw [Real.logb, add_mul, div_mul_cancel₀ _ w667311.ne', one_mul]
    rw [Real.log_pow]
    have hki : (k i : ℝ) ≤ b + m * w188246 K0 m := by
      have : k i ≤ b + m * w188246 K0 m := Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
      exact_mod_cast this
    have hb : (b : ℝ) * Real.log 2 ≤ n' + Real.log A + 1 := by
      have h1 := hceil A hA1
      have h2 : (n' : ℝ) * Real.log 2 ≤ n' := mul_le_of_le_one_right w143865 w327265.le
      rw [w860044]; push_cast; linarith only [h1, h2, w327265]
    have hd : (w188246 K0 m : ℝ) * Real.log 2 ≤ 4 * m + c' * Θ + 1 := by
      have h1 := hceil K0 w490269
      have h2 : (4 * m : ℝ) * Real.log 2 ≤ 4 * m := mul_le_of_le_one_right (by positivity) w327265.le
      simp only [w188246]; push_cast; linarith only [h1, h2, w327265, w913212]
    have w453312 : (k i : ℝ) * Real.log 2 ≤ (b : ℝ) * Real.log 2 + m * ((w188246 K0 m : ℝ) * Real.log 2) := by
      linarith only [mul_le_mul_of_nonneg_right hki w667311.le]
    have w424745 : (m : ℝ) * ((w188246 K0 m : ℝ) * Real.log 2) ≤ m * (4 * m + c' * Θ + 1) :=
      mul_le_mul_of_nonneg_left hd hm0
    have p1 : (n' : ℝ) * Θ ≤ 2 * Θ ^ 3 := by linarith only [mul_le_mul_of_nonneg_right hn' w423507]
    have p2 : (c' : ℝ) * ((n' : ℝ) * Θ) ≤ c' * (2 * Θ ^ 3) := mul_le_mul_of_nonneg_left p1 w911698
    have w042049 : (m : ℝ) * (4 * m + c' * Θ + 1) ≤ Θ * (4 * Θ + c' * Θ + 1) :=
      mul_le_mul hm (by linarith only [hm]) (by linarith only [mul_nonneg w911698 w423507, hm0]) w423507
    have w182631 : (cF : ℝ) * Θ ≤ cF * Θ ^ 3 := mul_le_mul_of_nonneg_left w893703 w904562
    have w682313 : (c' : ℝ) * Θ ≤ c' * Θ ^ 3 := mul_le_mul_of_nonneg_left w893703 w911698
    have w734003 : (c' : ℝ) * Θ ^ 2 ≤ c' * Θ ^ 3 := mul_le_mul_of_nonneg_left w538745 w911698
    rw [w131366] at w826553
    have w137697 : (k i : ℝ) * Real.log 2 ≤ (3 + cF + 5 * c') * Θ ^ 3 := by
      linarith only [w453312, hb, w424745, w826553, hn', p1, p2, w042049, w182631, w682313, w734003, w134156, hsq, w285456]
    linarith only [w137697, hB]
  have w268580 : sc.τ ≤ ((sc.T ^ (c' + 20)) ^ cF)⁻¹ := by
    have h0 : 0 ≤ sc.e / sc.T := div_nonneg sc.w126749.le w404670.le
    have h1 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one w404670]; linarith only [sc.w174030, (div_le_one w404670).mpr w857782, w857782]
    have w020018 : sc.τ ≤ sc.e :=
      sc.w840497.trans ((pow_le_of_le_one h0 h1 (by norm_num)).trans (div_le_self sc.w126749.le w857782))
    exact w020018.trans (he.trans (inv_anti₀ (pow_pos w515259 _) w237152))
  have w679150 : ∀ i, (2 : ℝ) ^ k i ≤ Real.exp sc.T := fun i => by
    rw [← Real.exp_log (pow_pos two_pos (k i))]
    exact Real.exp_le_exp.mpr ((w890963 i).trans (by linarith only [w414016, Real.rpow_nonneg w404670.le (1 / 1000 : ℝ)]))
  have w143720 : w386538 cF sc' g' (sc.T ^ (c' + 20)) := w359747 cF _ hTT' w237152 w431139
  have h23 : 2 / sc.T ≤ 3 / sc.T := div_le_div_of_nonneg_right (by norm_num) w404670.le
  have h12 : 1 / sc.T ≤ 2 / sc.T := div_le_div_of_nonneg_right (by norm_num) w404670.le
  refine ⟨sc', g', k, w556666, rfl, rfl, rfl, rfl, rfl, w695357 _, rfl, ?_, ?_,
    fun i => (Nat.le_add_right n' _).trans (Nat.le_add_right b _), w432392 w490269 m b, w004267, w754179, w890963,
    w208736 g', ?_⟩
  · rw [w345549]; linarith only [h23]
  · rw [w345549]; linarith only [h12]
  · exact ⟨fun i => (hF w sc' g' (sc.T ^ (c' + 20)) hTT' le_rfl w143720 (w431139.trans w619423) w268580 w400518 _ (2 ^ k i)
      (w764470 sc'.n g'.β (g'.β * Real.exp (g'.K * g'.η))) (w136315 g' _)
      (w633754 _ _ _) (by push_cast; exact w322614 i) (by push_cast; exact w679150 i)).some⟩

end w920300.Filter
