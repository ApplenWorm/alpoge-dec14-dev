module
public import P.M26065
public import P.M34453
public import P.M94936
public import P.M07945
public import P.M60352
public import P.M67785
public import P.M14048
public import P.M22007

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w920300.v359527.w824194

theorem w339015 {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T) {N : ℕ} (hN : N ≠ 0) (h : a ^ N ≤ T) :
    a ≤ T ^ (1 / (N : ℝ)) := by
  rw [← pow_le_pow_iff_left₀ ha (Real.rpow_nonneg hT _) hN, ← Real.rpow_natCast (T ^ (1 / (N : ℝ))),
    ← Real.rpow_mul hT, one_div_mul_cancel (Nat.cast_ne_zero.2 hN), Real.rpow_one]
  exact h

theorem w079346 {n D : ℝ} (hn : 1 ≤ n) (hD : 0 ≤ D) : Real.sqrt (n * D ^ 2) ≤ n * D := by
  have h0 : 0 ≤ n * D ^ 2 * (n - 1) := mul_nonneg (mul_nonneg (by linarith) (sq_nonneg D)) (by linarith)
  calc Real.sqrt (n * D ^ 2) ≤ Real.sqrt ((n * D) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = n * D := Real.sqrt_sq (mul_nonneg (by linarith) hD)

theorem w330271 {T r : ℝ} (hT : 1 ≤ T) (hr : 0 ≤ r) (hx : r + 100 ≤ T ^ (1 / 1000 : ℝ)) :
    18 * (r + 1) ^ 2 * T ^ (-(1 / 3 : ℝ)) ≤ T ^ (-(1 / 243 : ℝ)) := by
  have w404670 : 0 < T := by linarith
  have hx3 : (T ^ (1 / 1000 : ℝ)) ^ 3 = T ^ (3 / 1000 : ℝ) := by
    rw [← Real.rpow_natCast (T ^ (1 / 1000 : ℝ)) 3, ← Real.rpow_mul w404670.le]
    norm_num
  have hle : 18 * (r + 1) ^ 2 ≤ (T ^ (1 / 1000 : ℝ)) ^ 3 := by
    have h1 : (r + 1) ^ 2 ≤ (T ^ (1 / 1000 : ℝ)) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    calc 18 * (r + 1) ^ 2 ≤ T ^ (1 / 1000 : ℝ) * (T ^ (1 / 1000 : ℝ)) ^ 2 :=
          mul_le_mul (by linarith) h1 (by positivity) (by linarith)
      _ = (T ^ (1 / 1000 : ℝ)) ^ 3 := by ring
  calc 18 * (r + 1) ^ 2 * T ^ (-(1 / 3 : ℝ)) ≤ (T ^ (1 / 1000 : ℝ)) ^ 3 * T ^ (-(1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg w404670.le _)
    _ = T ^ ((3 / 1000 : ℝ) + -(1 / 3 : ℝ)) := by rw [hx3, ← Real.rpow_add w404670]
    _ ≤ T ^ (-(1 / 243 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

theorem w173336 {T β ϖ : ℝ} (hT : 1 ≤ T) (hx : 100 ≤ T ^ (1 / 1000 : ℝ)) (hβ : T ≤ β) (hϖ : 2 / 5 * β ≤ ϖ) :
    3 * (4 * (2 * T ^ (-(1 / 243 : ℝ))) + 20 * T ^ (-(1 / 243 : ℝ)) + 100 / ϖ) ≤ 20 * T ^ (-(1 / 729 : ℝ)) := by
  have w404670 : 0 < T := by linarith
  have h5 : 0 ≤ T ^ (-(1 / 243 : ℝ)) := Real.rpow_nonneg w404670.le _
  have w911673 : 0 ≤ T ^ (-(1 / 729 : ℝ)) := Real.rpow_nonneg w404670.le _
  have h1 : 84 * T ^ (-(1 / 243 : ℝ)) ≤ T ^ (-(1 / 729 : ℝ)) := by
    calc 84 * T ^ (-(1 / 243 : ℝ)) ≤ T ^ (1 / 1000 : ℝ) * T ^ (-(1 / 243 : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) h5
      _ = T ^ ((1 / 1000 : ℝ) + -(1 / 243 : ℝ)) := (Real.rpow_add w404670 _ _).symm
      _ ≤ T ^ (-(1 / 729 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have w845218 : 0 < ϖ := by linarith
  have h2 : 3 * (100 / ϖ) ≤ 750 / T := by
    rw [← mul_div_assoc, div_le_div_iff₀ w845218 w404670]
    linarith
  have h3 : 750 / T ≤ T ^ (-(1 / 729 : ℝ)) := by
    have hxx : T ^ (1 / 1000 : ℝ) * T ^ (1 / 1000 : ℝ) = T ^ (2 / 1000 : ℝ) := by
      rw [← Real.rpow_add w404670]
      norm_num
    calc 750 / T ≤ T ^ (2 / 1000 : ℝ) / T := by
          rw [div_le_div_iff_of_pos_right w404670, ← hxx]
          nlinarith
      _ = T ^ ((2 / 1000 : ℝ) - 1) := (Real.rpow_sub_one w404670.ne' _).symm
      _ ≤ T ^ (-(1 / 729 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  generalize 100 / ϖ = A at h2 ⊢
  generalize 750 / T = B at h2 h3
  linarith

end w920300.v359527.w824194

namespace w920300.v359527.w350791
open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.v477383

set_option maxHeartbeats 800000 in
theorem w924297 {w : w883580.w178017} {sc : w816080} (hT : w648824.w841544 sc) {r : ℕ}
    (hx : (r : ℝ) + 100 ≤ sc.T ^ (1 / 1000 : ℝ))
    {Q Q' q q' : ℕ} [NeZero Q] [NeZero Q'] [NeZero q] [NeZero q']
    (w926830 : (q' : ℝ) * sc.T ^ 10 ≤ Q') (w071167 : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (w402867 : (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q)
    (w119461 : Real.log Q + Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ))
    {a : ℕ → ℝ → ℝ≥0} {g' : Unit × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (hab : ∀ α m μ, g' α m μ ≤ a m μ)
    (w611616 : ∀ α, w.w514595 sc Q (g' α)) (J : w.w514595 sc q a) (v : v617641) (w573381 : ∀ u : ℤ, v = some u → |u| ≤ 2) :
    Le w961946 (v173046.v493246 (fun _ : Unit × Fin (r + 1) => Q') v 0 (v173046.w782227 (Q := fun _ => Q) 0 w611616))
      (v173046.v493246 (fun _ : Unit × Fin (r + 1) => q') v 0 (v173046.w782227 (Q := fun _ => q) 0 fun _ => J))
      (2 * w648824.v670591 sc 5) := by
  classical
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w404670 : 0 < sc.T := by linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hcard : (Fintype.card (Unit × Fin (r + 1)) : ℝ) = r + 1 := by simp
  have hnm : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [hcard]; linarith
  have w071735 : 0 ≤ Real.log (Q : ℝ) := Real.log_natCast_nonneg Q
  have w668082 : 0 ≤ Real.log (Q' : ℝ) := Real.log_natCast_nonneg Q'
  have w216720 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ w857782 (by norm_num)
  have hQq : (q : ℝ) * sc.T ^ 4 ≤ Q := le_trans (mul_le_mul_of_nonneg_left w216720 (Nat.cast_nonneg _)) w071167
  have w869645 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have w254762 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hxx : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) = sc.T ^ ((1 / 1000 : ℝ) + 1 / 1000) :=
          (Real.rpow_add w404670 _ _).symm
      _ ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have w037412 : 0 ≤ w648824.v670591 sc 1 := Real.rpow_nonneg w404670.le _
  have he1 : w648824.v670591 sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by rw [w648824.v670591]; norm_num
  have w337467 : w648824.v670591 sc 5 = sc.T ^ (-(1 / 243 : ℝ)) := by rw [w648824.v670591]; norm_num
  have hc : ∀ α : Unit × Fin (r + 1), ((((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + 0 : ℝ≥0) : ℝ) ≤ r := fun α => by
    simp only [add_zero, NNReal.coe_natCast]
    exact_mod_cast Nat.sub_le _ _
  have h1 : ∀ α : Unit × Fin (r + 1), Le (w648824.w549808 Q q)
      (w889322.smul ((((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + 0)) (w611616 α).tow223076.tow889322)
      (w889322.smul ((((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + 0)) J.tow223076.tow889322) (r * w648824.v670591 sc 1) := fun α =>
    v477383.w879698 (v477383.w196144 (w648824.w575921 (hab α) (w611616 α) J hQq hT w869645) _)
      (mul_le_mul_of_nonneg_right (hc α) w037412)
  have hpi : Le w961946 (v173046.w782227 (Q := fun _ => Q) 0 w611616) (v173046.w782227 (Q := fun _ => q) 0 fun _ => J)
      (Real.sqrt (∑ _α : Unit × Fin (r + 1), ((r : ℝ) * w648824.v670591 sc 1) ^ 2)) := v477383.w361091 h1
  have hsq : Real.sqrt (∑ _α : Unit × Fin (r + 1), ((r : ℝ) * w648824.v670591 sc 1) ^ 2) ≤ (r + 1) * (r * w648824.v670591 sc 1) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    exact w824194.w079346 (by linarith) (mul_nonneg hr0 w037412)
  have w245098 := w210502 hT (Φ := Unit) (r := r) 0 hnm (Q := fun _ => Q) (fun _ => w869645) w611616
    (S := (r + 1) * Real.log Q) (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard])
  have hS : Real.log (∏ _α : Unit × Fin (r + 1), (Q : ℝ)) ≤ (r + 1) * Real.log Q := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, hcard]
  have w463900 : Real.log (∏ _α : Unit × Fin (r + 1), (Q' : ℝ)) + Real.log (∏ _α : Unit × Fin (r + 1), (Q : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    rw [Finset.prod_const, Finset.prod_const, Finset.card_univ, Real.log_pow, Real.log_pow, hcard]
    have h2 : ((r : ℝ) + 1) * (Real.log Q + Real.log Q') ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
      mul_le_mul (by linarith) w119461 (by linarith) (Real.rpow_nonneg w404670.le _)
    have h3 : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
      rw [← Real.rpow_add w404670]
      exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    linarith
  have hq : ∀ _α _β : Unit × Fin (r + 1), (3 : ℝ) ^ r * (r + 1) * (q' : ℝ) * sc.T ^ 4 ≤ q := fun _ _ => by
    have h0 : (0 : ℝ) ≤ (q' : ℝ) * 3 ^ r * (r + 1) := by positivity
    calc (3 : ℝ) ^ r * (r + 1) * q' * sc.T ^ 4 = ((q' : ℝ) * 3 ^ r * (r + 1)) * sc.T ^ 4 := by ring
      _ ≤ ((q' : ℝ) * 3 ^ r * (r + 1)) * sc.T ^ 10 := mul_le_mul_of_nonneg_left w216720 h0
      _ ≤ q := w402867
  have w023342 := v173046.w338911 (Q := fun _ => Q) (q := fun _ => q) (Q' := fun _ => Q') (q' := fun _ => q')
    hT v w573381 0 (by simp only [NNReal.coe_zero, add_zero]; linarith) _ _ (v477383.w879698 hpi hsq) w245098 hS
    (fun _ => le_trans (mul_le_mul_of_nonneg_left w216720 (Nat.cast_nonneg _)) w926830) hq w463900 hnm
  refine v477383.w879698 w023342 ?_
  have w886785 : ((r : ℝ) + 1) * Real.log Q ≤ sc.T := by
    have : ((r : ℝ) + 1) * Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
      mul_le_mul (by linarith) w869645 w071735 (Real.rpow_nonneg w404670.le _)
    linarith
  have hk : w001460 (sc.T ^ (-3 : ℝ)) (((r : ℝ) + 1) * Real.log Q) ≤ 2 * w648824.v670591 sc 1 := by
    rw [he1]
    unfold w001460
    have ha : (sc.T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) ≤ sc.T ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_mul w404670.le]
      exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    have hb : sc.T ^ (-3 : ℝ) * (((r : ℝ) + 1) * Real.log Q) ≤ sc.T ^ (-(2 / 3 : ℝ)) := by
      calc sc.T ^ (-3 : ℝ) * (((r : ℝ) + 1) * Real.log Q) ≤ sc.T ^ (-3 : ℝ) * sc.T :=
            mul_le_mul_of_nonneg_left w886785 (Real.rpow_nonneg w404670.le _)
        _ = sc.T ^ ((-3 : ℝ) + 1) := by rw [Real.rpow_add w404670, Real.rpow_one]
        _ ≤ sc.T ^ (-(2 / 3 : ℝ)) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    have w886000 : (2 * sc.T ^ (-(1 / 3 : ℝ))) ^ 2 = 4 * sc.T ^ (-(2 / 3 : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast (sc.T ^ (-(1 / 3 : ℝ))) 2, ← Real.rpow_mul w404670.le]
      norm_num
    have h2n : 0 ≤ 2 * sc.T ^ (-(1 / 3 : ℝ)) := mul_nonneg (by norm_num) (Real.rpow_nonneg w404670.le _)
    calc Real.sqrt (3 * (sc.T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + sc.T ^ (-3 : ℝ) * (((r : ℝ) + 1) * Real.log Q))
        ≤ Real.sqrt ((2 * sc.T ^ (-(1 / 3 : ℝ))) ^ 2) := Real.sqrt_le_sqrt (by rw [w886000]; linarith)
      _ = 2 * sc.T ^ (-(1 / 3 : ℝ)) := Real.sqrt_sq h2n
  have w890153 : Real.sqrt (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ r + 1 := by
    rw [hcard]
    calc Real.sqrt ((r : ℝ) + 1) ≤ Real.sqrt (((r : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = r + 1 := Real.sqrt_sq (by linarith)
  have a3 := w824194.w330271 w857782 hr0 hx
  rw [← he1, ← w337467] at a3
  simp only [NNReal.coe_zero, add_zero]
  have a1 : (r : ℝ) * w648824.v670591 sc 1 * Real.sqrt (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤
      r * w648824.v670591 sc 1 * (r + 1) := mul_le_mul_of_nonneg_left w890153 (mul_nonneg hr0 w037412)
  have a2 : 8 * (r : ℝ) * w001460 (sc.T ^ (-3 : ℝ)) (((r : ℝ) + 1) * Real.log Q) ≤ 8 * r * (2 * w648824.v670591 sc 1) :=
    mul_le_mul_of_nonneg_left hk (by positivity)
  nlinarith [mul_nonneg (mul_nonneg hr0 hr0) w037412, mul_nonneg hr0 w037412]

end w920300.v359527.w350791

namespace w920300.v359527
open w883580 w357961 w357961.w080701 w903466 v767560 w920300.w047857 w920300.Filter

set_option maxHeartbeats 800000 in
theorem w055612 : ∃ c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g →
    (g.β * sc.T) ^ c ≤ sc.G → w648824.w841544 sc → sc.G ^ c ≤ sc.ω.Λ →
    ∀ (Θ : ℝ) (r m k : ℕ), 1 ≤ r → m + k = r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.w158275 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q Q' q q' : ℕ) [NeZero Q] [NeZero Q'] [NeZero q] [NeZero q'], (q' : ℝ) * sc.T ^ 10 ≤ Q' → (q : ℝ) * sc.T ^ 10 ≤ Q →
      (Q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q →
      Real.log Q + Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) → Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) →
      10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' →
    ∀ (J₁ : ∀ α, w.w514595 sc Q (w557181 g f r k α)) (w119405 : ∀ α, w.w514595 sc Q (w929982 g f r m α))
      (J : w.w514595 sc q (w501028 g f)),
      Le w961946 (w703146 r k m J₁ w119405 Q' ϖ R) (w002081 r 0 J q' ϖ R) (20 * w648824.v670591 sc 6) := by
  refine ⟨2000, ?_⟩
  intro w sc g w106278 w020408 hT w463715 Θ r m k w130185 w276816 w792401 w156941 hΘ w731313 w377093 w447112 w449610 ϖ i₀ w026676 hϖ f _hf w478544 R hR
    w216375 Q Q' q q' _ _ _ _ w926830 w071167 w058804 w402867 w119461 w142431 hτ J₁ w119405 J
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w404670 : 0 < sc.T := by linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have w155282 : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h := w824194.w339015 (pow_nonneg (by linarith : (0 : ℝ) ≤ Θ) 2) w404670.le (N := 1000) (by norm_num)
      (by rw [← pow_mul]; exact w731313)
    simpa using h
  have hx : (r : ℝ) + 100 ≤ sc.T ^ (1 / 1000 : ℝ) := by nlinarith
  obtain ⟨-, hW⟩ := w106278
  unfold w386538 at hW
  obtain ⟨-, -, w874779, -⟩ := hW
  have hβ : sc.T ≤ g.β := le_trans (le_self_pow₀ w857782 (by norm_num)) w874779
  have w845218 : 2 / 5 * g.β ≤ (ϖ : ℝ) := by
    rw [hϖ]
    have := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg i₀) g.w890138.le)
    nlinarith [g.w751549]
  have w209166 : (0 : ℝ) < ϖ := by linarith [g.w751549]
  have w041374 : (0 : ℝ≥0) < ϖ := NNReal.coe_pos.1 w209166
  have w889387 : sc.G ^ 2 ≤ (R : ℝ) / (ϖ : ℝ) := (le_div_iff₀ w209166).2 (by linarith)
  have w579850 : (q' : ℝ) ≤ Q' := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ w857782)) w926830
  have w023933 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' := le_trans hτ (mul_le_mul_of_nonneg_left w579850 sc.w282656.le)
  have hnm : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by simp; linarith
  have w351557 : ∀ v : v617641, ((w364621 v : ℝ≥0) : ℝ) ≤ 4 := fun v => by cases v <;> norm_num [w364621]
  have h0 : ∀ v : v617641, w794213 0 v = 0 := fun v => by cases v <;> simp [w794213]
  have w337467 : 0 ≤ w648824.v670591 sc 5 := Real.rpow_nonneg w404670.le _
  have hE : ∀ v : v617641, (∀ u : ℤ, v = some u → |u| ≤ 2) → ∀ {g' : Unit × Fin (r + 1) → ℕ → ℝ → ℝ≥0},
      (∀ α m μ, g' α m μ ≤ w501028 g f m μ) → ∀ w611616 : ∀ α, w.w514595 sc Q (g' α),
      Le w961946 (w889322.smul (w364621 v) (v173046.v493246 (fun _ : Unit × Fin (r + 1) => Q') v 0 (v173046.w782227 (Q := fun _ => Q) 0 w611616)))
        (w889322.smul (w364621 v) (v173046.v493246 (fun _ : Unit × Fin (r + 1) => q') v (w794213 0 v)
          (v173046.w782227 (Q := fun _ => q) (w794213 0 v) fun _ => J))) (4 * (2 * w648824.v670591 sc 5)) := by
    intro v w573381 g' hab w611616
    rw [h0 v]
    refine v477383.w879698 (v477383.w196144 (w350791.w924297 hT hx w926830 w071167 w402867 w119461 hab w611616 J v w573381) _) ?_
    exact mul_le_mul_of_nonneg_right (w351557 v) (by linarith)
  have hIs : ∀ v : v617641, (∀ u : ℤ, v = some u → |u| ≤ 2) → ∀ {g' : Unit × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
      (w611616 : ∀ α, w.w514595 sc Q (g' α)),
      v477383.w790130 (w889322.smul (w364621 v) (v173046.v493246 (fun _ : Unit × Fin (r + 1) => Q') v 0 (v173046.w782227 (Q := fun _ => Q) 0 w611616)))
        ((R : ℝ) / (ϖ : ℝ)) (w648824.v670591 sc 5) := by
    intro v w573381 g' w611616
    refine v468098.w963775.w186290 (v173046.w341179 (Q' := fun _ => Q') hT v w573381 0 (w364621 v) ?_ w611616 (fun _ => w023933)
      (fun _ => w119461) hnm) w889387
    have := w351557 v
    simp only [NNReal.coe_zero, add_zero]
    linarith
  have w060340 : ∀ v : v617641, (∀ u : ℤ, v = some u → |u| ≤ 2) →
      v477383.w790130 (w889322.smul (w364621 v) (v173046.v493246 (fun _ : Unit × Fin (r + 1) => q') v (w794213 0 v)
          (v173046.w782227 (Q := fun _ => q) (w794213 0 v) fun _ => J))) ((R : ℝ) / (ϖ : ℝ)) (w648824.v670591 sc 5) := by
    intro v w573381
    rw [h0 v]
    refine v468098.w963775.w186290 (v173046.w341179 (Q' := fun _ => q') hT v w573381 0 (w364621 v) ?_ (fun _ => J)
      (fun _ => hτ) (fun _ => w142431) hnm) w889387
    have := w351557 v
    simp only [NNReal.coe_zero, add_zero]
    linarith
  have w800715 : ∀ α m' μ, w557181 g f r k α m' μ ≤ w501028 g f m' μ := fun α m' μ => by
    unfold w557181; split_ifs <;> simp
  have w539582 : ∀ α m' μ, w929982 g f r m α m' μ ≤ w501028 g f m' μ := fun α m' μ => by
    unfold w929982; split_ifs <;> simp
  have w304552 : ∀ u : ℤ, (some (-2) : v617641) = some u → |u| ≤ 2 := fun u hu => by
    obtain rfl := Option.some.inj hu; norm_num
  have hm1 : ∀ u : ℤ, (some (-1) : v617641) = some u → |u| ≤ 2 := fun u hu => by
    obtain rfl := Option.some.inj hu; norm_num
  have hinf : ∀ u : ℤ, (none : v617641) = some u → |u| ≤ 2 := fun u hu => by simp at hu
  have w167635 : v477383.w318935 (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by decide, fun v => by simp⟩
  unfold w703146 w002081 w966174
  refine v477383.w879698 (v477383.w196144 (v477383.w322387 w999859 w167635 (by norm_num) w041374 (δ := 4 * (2 * w648824.v670591 sc 5))
    (o := w648824.v670591 sc 5) ?_ ?_ ?_) 3) ?_
  · intro i
    fin_cases i
    · exact hE none hinf w539582 w119405
    · exact hE (some (-2)) w304552 w800715 J₁
    · exact hE (some (-1)) hm1 w800715 J₁
  · intro i
    fin_cases i
    · exact hIs none hinf w119405
    · exact hIs (some (-2)) w304552 J₁
    · exact hIs (some (-1)) hm1 J₁
  · intro i
    fin_cases i
    · exact w060340 none hinf
    · exact w060340 (some (-2)) w304552
    · exact w060340 (some (-1)) hm1
  · have hF := w824194.w173336 w857782 (by linarith) hβ w845218
    have w500841 : w648824.v670591 sc 5 = sc.T ^ (-(1 / 243 : ℝ)) := by rw [w648824.v670591]; norm_num
    have w277240 : w648824.v670591 sc 6 = sc.T ^ (-(1 / 729 : ℝ)) := by rw [w648824.v670591]; norm_num
    rw [← w500841, ← w277240] at hF
    push_cast
    linarith

end w920300.v359527

