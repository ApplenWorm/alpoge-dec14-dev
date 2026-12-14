module
public import P.M09698
public import P.M60352
public import P.M67785
public import P.M27969
public import P.M63204
public import P.M00916
public import P.M88786

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Pair

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

theorem w584353 {sc : w816080} (hT : w648824.w841544 sc) {c τ S : ℝ}
    (hc : c ≤ sc.T ^ (1 / 1000 : ℝ)) (w551961 : 0 ≤ τ) (hτ : τ ≤ sc.T ^ (-9 : ℝ)) (hS : S ≤ sc.T) :
    2 * (w648824.v670591 sc 1 * √c) + 8 * w001460 τ S ≤ w648824.v670591 sc 5 := by
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have e1 : w648824.v670591 sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by simp [w648824.v670591]
  have w574061 : w648824.v670591 sc 5 = sc.T ^ (-(1 / 243 : ℝ)) := by simp [w648824.v670591]; norm_num
  have hsq : √c ≤ sc.T ^ (1 / 2000 : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [← Real.rpow_natCast, ← Real.rpow_mul w404670.le]; norm_num; exact hc
  have hA : w648824.v670591 sc 1 * √c ≤ sc.T ^ (-(1 / 4 : ℝ)) := by
    rw [e1]
    calc sc.T ^ (-(1 / 3 : ℝ)) * √c ≤ sc.T ^ (-(1 / 3 : ℝ)) * sc.T ^ (1 / 2000 : ℝ) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = sc.T ^ (-(1 / 3 : ℝ) + 1 / 2000) := (Real.rpow_add w404670 _ _).symm
      _ ≤ sc.T ^ (-(1 / 4 : ℝ)) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w822509 : τ ^ ((3 : ℝ) / 4) ≤ sc.T ^ (-6 : ℝ) := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (sc.T ^ (-9 : ℝ)) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow w551961 hτ (by norm_num)
      _ = sc.T ^ ((-9 : ℝ) * (3 / 4)) := (Real.rpow_mul w404670.le _ _).symm
      _ ≤ sc.T ^ (-6 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w438600 : τ * S ≤ sc.T ^ (-6 : ℝ) := by
    calc τ * S ≤ sc.T ^ (-9 : ℝ) * sc.T := by
          rcases le_total 0 S with h | h
          · exact mul_le_mul hτ hS h (by positivity)
          · nlinarith [Real.rpow_nonneg w404670.le (-9 : ℝ)]
      _ = sc.T ^ ((-9 : ℝ) + 1) := by rw [Real.rpow_add w404670, Real.rpow_one]
      _ ≤ sc.T ^ (-6 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w911673 : sc.T ^ (-6 : ℝ) ≤ (sc.T ^ (-(1 / 4 : ℝ))) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have hk : w001460 τ S ≤ 2 * sc.T ^ (-(1 / 4 : ℝ)) := by
    unfold w001460
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.rpow_nonneg w404670.le (-(1 / 4 : ℝ))]
  have w619423 : (18 : ℝ) * sc.T ^ (-(1 / 4 : ℝ)) ≤ sc.T ^ (-(1 / 243 : ℝ)) := by
    have w643135 : (18 : ℝ) ≤ sc.T ^ ((1 / 4 : ℝ) - 1 / 243) := by
      have hT' : (10 : ℝ) ^ (5000 : ℝ) ≤ sc.T := by
        rw [show (5000 : ℝ) = ((5000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact hT.1
      have : (100 : ℝ) ≤ sc.T ^ ((1 / 4 : ℝ) - 1 / 243) := by
        calc (100 : ℝ) ≤ (10 : ℝ) ^ ((1000 : ℕ) : ℝ) := by
              rw [Real.rpow_natCast]
              exact le_trans (by norm_num : (100 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))
          _ = ((10 : ℝ) ^ (5000 : ℝ)) ^ (1 / 5 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ sc.T ^ (1 / 5 : ℝ) := Real.rpow_le_rpow (by positivity) hT' (by norm_num)
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      linarith
    calc (18 : ℝ) * sc.T ^ (-(1 / 4 : ℝ)) ≤ sc.T ^ ((1 / 4 : ℝ) - 1 / 243) * sc.T ^ (-(1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right w643135 (by positivity)
      _ = sc.T ^ (-(1 / 243 : ℝ)) := by rw [← Real.rpow_add w404670]; norm_num
  rw [w574061]
  linarith [w619423, hA, hk]
theorem w847430 {U : Type*} [Fintype U] (N N₁ : ℕ) [NeZero N] (ξ : U → ZMod N) (d : U → ℕ)
    (hd : ∀ q, d q ≤ N₁) (u : ZMod N → U → U) (hu : ∀ t, Function.Bijective (u t))
    (hξ : ∀ t q, ξ (u t q) = ξ q + t) (hdu : ∀ t q, d (u t q) = d q) :
    N * (Finset.univ.filter fun q => N ≤ (ξ q).val + d q).card ≤ N₁ * Fintype.card U := by
  classical
  have key : ∀ t, (Finset.univ.filter fun q => N ≤ (ξ (u t q)).val + d (u t q)).card =
      (Finset.univ.filter fun q => N ≤ (ξ q).val + d q).card := by
    intro t
    refine Finset.card_nbij (u t) ?_ ?_ ?_
    · intro a ha; simpa using ha
    · intro a _ b _ h; exact (hu t).1 h
    · intro b hb
      obtain ⟨a, ha⟩ := (hu t).2 b
      exact ⟨a, by simpa [ha] using hb, ha⟩
  have fib : ∀ q, (Finset.univ.filter fun t : ZMod N => N ≤ (ξ (u t q)).val + d (u t q)).card ≤ N₁ := by
    intro q
    have hle : (Finset.univ.filter fun t : ZMod N => N ≤ (ξ (u t q)).val + d (u t q)).card ≤
        (Finset.Ico (N - d q) N).card := by
      apply Finset.card_le_card_of_injOn (fun t => (ξ q + t).val)
      · intro t ht
        have ht' : N ≤ (ξ (u t q)).val + d (u t q) := by simpa using ht
        rw [hξ, hdu] at ht'
        have hlt := ZMod.val_lt (ξ q + t)
        simp only [Finset.coe_Ico, Set.mem_Ico]
        omega
      · intro a _ b _ h; exact add_left_cancel (ZMod.val_injective N h)
    rw [Nat.card_Ico] at hle; have := hd q; omega
  calc N * (Finset.univ.filter fun q => N ≤ (ξ q).val + d q).card
      = ∑ _t : ZMod N, (Finset.univ.filter fun q => N ≤ (ξ q).val + d q).card := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
    _ = ∑ t : ZMod N, (Finset.univ.filter fun q => N ≤ (ξ (u t q)).val + d (u t q)).card :=
        Finset.sum_congr rfl fun t _ => (key t).symm
    _ = ∑ t : ZMod N, ∑ q : U, if N ≤ (ξ (u t q)).val + d (u t q) then 1 else 0 := by
        simp only [Finset.card_filter]
    _ = ∑ q : U, ∑ t : ZMod N, if N ≤ (ξ (u t q)).val + d (u t q) then 1 else 0 := Finset.sum_comm
    _ = ∑ q : U, (Finset.univ.filter fun t : ZMod N => N ≤ (ξ (u t q)).val + d (u t q)).card := by
        simp only [Finset.card_filter]
    _ ≤ ∑ _q : U, N₁ := Finset.sum_le_sum fun q _ => fib q
    _ = N₁ * Fintype.card U := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
theorem w324905 {u q : ℝ} (hu : (10 : ℝ) ^ 8 ≤ u) (hq : 0 < q) (w396826 : Real.log q ≤ u / 2) :
    q * u ^ 10000 ≤ (⌊Real.exp u⌋₊ : ℝ) ∧ Real.log ⌊Real.exp u⌋₊ ≤ u ∧
      √u ≤ Real.log ⌊Real.exp u⌋₊ ∧ 1 ≤ ⌊Real.exp u⌋₊ := by
  have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu
  have hfl : Real.exp u - 1 < ⌊Real.exp u⌋₊ := Nat.sub_one_lt_floor _
  have w193468 : (⌊Real.exp u⌋₊ : ℝ) ≤ Real.exp u := Nat.floor_le (Real.exp_pos u).le
  have w423175 : q ≤ Real.exp (u / 2) := by
    rw [← Real.exp_log hq]; exact Real.exp_le_exp.mpr w396826
  have hlu : Real.log u ≤ u ^ (1 / 4 : ℝ) / (1 / 4) := Real.log_le_rpow_div hu0.le (by norm_num)
  set v := u ^ (1 / 4 : ℝ) with w826706
  have w961853 : 0 ≤ v := Real.rpow_nonneg hu0.le _
  have w085552 : v ^ 4 = u := by
    rw [w826706, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; norm_num
  have w573381 : 100 ≤ v := by
    by_contra h
    have := pow_lt_pow_left₀ (lt_of_not_ge h) w961853 (by norm_num : (4 : ℕ) ≠ 0)
    rw [w085552] at this
    linarith
  have w677075 : (10 : ℝ) ^ 6 ≤ v ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) w573381 3
    norm_num at this ⊢; linarith
  have w667311 := Real.log_two_lt_d9
  have w036682 : Real.log 2 + 10000 * Real.log u ≤ u / 2 := by
    have w983444 : Real.log u ≤ 4 * v := by
      have e : v / (1 / 4) = 4 * v := by ring
      linarith
    have hu' : u = v * v ^ 3 := by rw [← w085552]; ring
    have hm := mul_le_mul_of_nonneg_left w677075 w961853
    linarith
  have w354342 : 2 * u ^ 10000 ≤ Real.exp (u / 2) := by
    have h2u : 2 * u ^ 10000 = Real.exp (Real.log 2 + 10000 * Real.log u) := by
      have e : (10000 : ℝ) * Real.log u = Real.log (u ^ 10000) := by rw [Real.log_pow]; norm_num
      rw [Real.exp_add, Real.exp_log (by norm_num), e, Real.exp_log (by positivity)]
    rw [h2u]; exact Real.exp_le_exp.mpr w036682
  have w152904 : 2 ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hsq : Real.exp (u / 2) * Real.exp (u / 2) = Real.exp u := by rw [← Real.exp_add]; ring_nf
  have hM1 : (1 : ℝ) < ⌊Real.exp u⌋₊ := by linarith
  refine ⟨?_, ?_, ?_, by exact_mod_cast hM1.le⟩
  · have hp : 0 ≤ u ^ 10000 := by positivity
    have h1 : q * u ^ 10000 ≤ Real.exp (u / 2) * u ^ 10000 := mul_le_mul_of_nonneg_right w423175 hp
    have h2 : Real.exp (u / 2) * (2 * u ^ 10000) ≤ Real.exp (u / 2) * Real.exp (u / 2) :=
      mul_le_mul_of_nonneg_left w354342 (Real.exp_pos _).le
    linarith
  · calc Real.log ⌊Real.exp u⌋₊ ≤ Real.log (Real.exp u) := Real.log_le_log (by linarith) w193468
      _ = u := Real.log_exp u
  · have he : Real.exp (u - 1) ≤ Real.exp u - 1 := by
      have h1 : Real.exp u = Real.exp (u - 1) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
      have h2 : 1 ≤ Real.exp (u - 1) := Real.one_le_exp (by linarith)
      have h3 := Real.exp_one_gt_d9
      rw [h1]; nlinarith
    have w463900 : u - 1 ≤ Real.log ⌊Real.exp u⌋₊ := by
      rw [← Real.log_exp (u - 1)]
      exact Real.log_le_log (Real.exp_pos _) (by linarith)
    have hs := Real.sq_sqrt hu0.le
    have hs0 := Real.sqrt_nonneg u
    nlinarith

end w920300.Pair
