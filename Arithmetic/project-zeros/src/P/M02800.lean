module
public import P.M16458
public import P.M57933

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w990366.w512535

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.v468098

theorem w722003 (v : Fin 3) : ∀ u : ℤ, (some (w592841 v) : v617641) = some u → |u| ≤ 2 := by
  intro u hu
  obtain rfl := Option.some.inj hu
  fin_cases v <;> simp [w592841]

theorem w091742 {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : v037641 h η β r k₀) : 1 ≤ w021946 β r := by
  unfold w021946
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  rw [Nat.ceil_eq_zero] at h0
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast hN.w879364
  have : 0 < 60 * (r : ℝ) / β := div_pos (by linarith) hN.w751549
  linarith

theorem w026457 {Φ : Type} [Fintype Φ] [Nonempty Φ] {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : v037641 h η β r k₀) :
    (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ Fintype.card (w386538 Φ β r) ∧
      (w021946 β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ Fintype.card (w386538 Φ β r) := by
  have h1 := w091742 hN
  have hΦ : 1 ≤ Fintype.card Φ := Fintype.card_pos
  have hc : Fintype.card (w386538 Φ β r) = Fintype.card Φ * (r + 1) * (w021946 β r + 1) := by
    simp [w386538, Fintype.card_prod, Fintype.card_fin]
  have hc' : Fintype.card (Φ × Fin (r + 1)) = Fintype.card Φ * (r + 1) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  constructor
  · rw [hc, hc']
    exact_mod_cast Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  · have hn : w021946 β r + 2 * r ≤ Fintype.card (w386538 Φ β r) := by
      rw [hc]
      have : (r + 1) * (w021946 β r + 1) ≤ Fintype.card Φ * (r + 1) * (w021946 β r + 1) := by
        rw [mul_assoc]
        exact Nat.le_mul_of_pos_left _ hΦ
      nlinarith
    have : ((2 * r : ℝ≥0) : ℝ) = ((2 * r : ℕ) : ℝ) := by push_cast; rfl
    rw [this]
    exact_mod_cast hn

set_option maxHeartbeats 800000 in
theorem w264021 {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    [Nonempty Φ] {k₀ : ℤ} {w272274 Q : ℕ} [NeZero w272274] [NeZero Q] (hN : v037641 h η β r k₀) (w890153 : w648824.w841544 sc)
    (hM : (Fintype.card (w386538 Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (J : ∀ x : w386538 Φ β r, w.w514595 sc w272274 ((w772776 (β := β) h η k₀ x).w321324 h η))
    (w196975 : ∀ x : w386538 Φ β r, w.w514595 sc w272274 ((w426205.w183633 h η β r k₀ x).w321324 h η)) {δ : ℝ}
    (w752278 : w623087 (w889322.smul (w288658 β r : ℝ≥0) (w889322.v361912 fun x => (J x).tow223076.tow889322)) (v173046.w782227 (2 * r : ℝ≥0) w196975) δ)
    (hQ : 4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * Q ≤ w272274) (hQ' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q)
    (w463900 : Real.log w272274 ≤ sc.T ^ (1 / 1000 : ℝ)) (v : Fin 3) (X : w131897 → w502244.Box fun _ : w386538 Φ β r => Q)
    (hX : w369767 X) :
    Real.sqrt (∑ x : w386538 Φ β r, w081091 sc.n ((w772776 (β := β) h η k₀ x).w321324 h η) ((w772776 (β := β) h η k₀ x).w321324 h η)) -
        w648824.v670591 sc 5 / (w288658 β r : ℝ) - δ / (w288658 β r : ℝ) ≤
      w225675 ((w803705 (some (w592841 v)) Q (w889322.v361912 fun x => (J x).tow223076.tow889322)).Y X) := by
  obtain ⟨hnm, hρ⟩ := w026457 (Φ := Φ) hN
  have w857782 : (1 : ℝ) ≤ sc.T := by
    have w754179 : (1 : ℝ) ≤ 10 ^ 5000 := one_le_pow₀ (by norm_num)
    exact w754179.trans w890153.1
  have w853793 : 3 ^ w021946 β r * (w021946 β r + 1) * (Q : ℝ) * sc.T ^ 10 ≤ w272274 := by
    refine le_trans ?_ hQ
    have w341115 : (3 : ℝ) ^ w021946 β r ≤ 4 ^ w021946 β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hp : 0 ≤ ((w021946 β r : ℝ) + 1) * (Q : ℝ) * sc.T ^ 10 := by positivity
    nlinarith [w341115, hp]
  have hl := w456239 (w := w) (Φ := Φ × Fin (r + 1)) (m := w021946 β r) (Q := w272274) (Q' := Q) w890153
    (some (w592841 v)) (w722003 v) (2 * r : ℝ≥0) (hρ.trans hM) w196975 w853793 hQ' w463900 hM X hX
  have hsum : (∑ α : w386538 Φ β r, ((((w021946 β r - (α.2 : ℕ) : ℕ) : ℝ≥0) + (2 * r : ℝ≥0) : ℝ≥0) : ℝ) ^ 2 *
      w081091 sc.n ((w426205.w183633 h η β r k₀ α).w321324 h η) ((w426205.w183633 h η β r k₀ α).w321324 h η)) =
      (w288658 β r : ℝ) ^ 2 * ∑ x : w386538 Φ β r, w081091 sc.n ((w772776 (β := β) h η k₀ x).w321324 h η)
        ((w772776 (β := β) h η k₀ x).w321324 h η) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← w214453, ← w426205.w001316, w426205.w671271 hN x, w426205.w001316, w214453]
    simp
  rw [hsum] at hl
  have w401770 : (0 : ℝ) < w288658 β r := by
    have := w091742 hN
    unfold w288658
    exact_mod_cast (by omega : 0 < w021946 β r + 2 * r)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq w401770.le] at hl
  have hE := v173046.w074270 (q' := fun _ : w386538 Φ β r => Q) (some (w592841 v)) (2 * r : ℝ≥0) w752278 X hX
  have w631905 := dist_triangle ((v173046.v493246 (fun _ : w386538 Φ β r => Q) (some (w592841 v)) (2 * r : ℝ≥0)
      (v173046.w782227 (2 * r : ℝ≥0) w196975)).Y X)
    ((v173046.v493246 (fun _ : w386538 Φ β r => Q) (some (w592841 v)) (2 * r : ℝ≥0)
      (w889322.smul (w288658 β r : ℝ≥0) (w889322.v361912 fun x => (J x).tow223076.tow889322))).Y X) 0
  rw [dist_comm] at hE
  have w068746 : w225675 ((w803705 (some (w592841 v)) Q (w889322.v361912 fun x => (J x).tow223076.tow889322)).Y X) =
      (w288658 β r : ℝ)⁻¹ * w225675 ((v173046.v493246 (fun _ : w386538 Φ β r => Q) (some (w592841 v)) (2 * r : ℝ≥0)
        (w889322.smul (w288658 β r : ℝ≥0) (w889322.v361912 fun x => (J x).tow223076.tow889322))).Y X) := by
    change w225675 (((w288658 β r : ℝ≥0))⁻¹ • _) = _
    rw [w889675]
    simp
  rw [w068746]
  unfold w225675 at hl ⊢
  rw [div_eq_inv_mul, div_eq_inv_mul]
  have hinv : 0 < (w288658 β r : ℝ)⁻¹ := inv_pos.2 w401770
  have key : (w288658 β r : ℝ) * Real.sqrt (∑ x : w386538 Φ β r, w081091 sc.n ((w772776 (β := β) h η k₀ x).w321324 h η)
      ((w772776 (β := β) h η k₀ x).w321324 h η)) - w648824.v670591 sc 5 - δ ≤
      dist ((v173046.v493246 (fun _ : w386538 Φ β r => Q) (some (w592841 v)) (2 * r : ℝ≥0)
        (w889322.smul (w288658 β r : ℝ≥0) (w889322.v361912 fun x => (J x).tow223076.tow889322))).Y X) 0 := by linarith
  have := mul_le_mul_of_nonneg_left key hinv.le
  rw [mul_sub, mul_sub, ← mul_assoc, inv_mul_cancel₀ w401770.ne', one_mul] at this
  linarith

end w920300.v468098.w990366.w512535
