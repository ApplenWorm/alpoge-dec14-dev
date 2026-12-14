module
public import P.M03453
public import P.M07945
public import P.M60501
public import P.M07714
public import P.M52545
public import P.M59365

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w438565

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.v468098

def w279231 (β : ℝ) (r : ℕ) (l : Fin (w021946 β r + 1)) : ℝ≥0 :=
  ((w021946 β r - l + r : ℕ) : ℝ≥0) / (((w021946 β r - (l : ℕ) : ℕ) : ℝ≥0) + 2 * r)

def w327204 {Φ : Type} (h η β : ℝ) (r : ℕ) (w914655 : Φ × Fin (r + 1) → w189047) : w386538 Φ β r → ℕ → ℝ → ℝ≥0 :=
  fun x => w279231 β r x.2 • (w914655 x.1).w321324 h η

theorem w549947 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U w683295 US zc : ℝ} {w914655 : Φ × Fin (r + 1) → w189047} {Q : ℕ} [NeZero Q],
    v037641 h η β r k₀ → w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 →
    (∀ α j k, (w914655 α j k : ℝ) ≤ r * ((w914655 α j k : ℝ) - w914655 α (j + 1) k)) →
    (∀ α j k, w914655 α j k ≤ v599355.w929785 r η k₀ α.2 j k) → (∀ α j k, ¬ v599355.w864605 η k → w914655 α j k = 0) →
    w683295 ≤ Real.log Q → Real.log Q ≤ US →
    ∀ J : ∀ α : Φ × Fin (r + 1), w.w514595 sc Q ((w914655 α).w321324 h η),
      ∃ w196975 : ∀ x : w386538 Φ β r, w.w514595 sc Q (w327204 h η β r w914655 x),
        w623087 (w889322.smul (w288658 β r : ℝ≥0) (v640107 (β := β) (w889322.v361912 fun α => (J α).tow223076.tow889322)))
          (v173046.w782227 (2 * r : ℝ≥0) w196975)
          ((w288658 β r : ℝ) * w648824.v670591 sc 1 * Real.sqrt (Fintype.card (w386538 Φ β r))) := by
  refine ⟨0, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U w683295 US zc w914655 Q _ hN hR w764736 hle _ hlo hhi J
  have w531659 : ∀ l : Fin (w021946 β r + 1), w279231 β r l ≤ 1 := fun l => by
    unfold w279231
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast (show w021946 β r - (l : ℕ) + r ≤ w021946 β r - (l : ℕ) + 2 * r by omega)
  have w112801 : ∀ x : w386538 Φ β r, (w279231 β r x.2 • w914655 x.1).v364617 r k₀ (w517947 η) := fun x =>
    w318257.w351821 hN (i := x.1.2) _ (w531659 x.2) (w764736 x.1) (hle x.1)
  have w639965 : ∀ x : w386538 Φ β r, Nonempty (w.w514595 sc Q (w327204 h η β r w914655 x)) := fun x => by
    have hs := (hR.w746093 _ (w112801 x)).1 Q hlo hhi
    rw [w318257.w001316] at hs
    exact hs
  refine ⟨fun x => (w639965 x).some, ?_⟩
  set w196975 : ∀ x : w386538 Φ β r, w.w514595 sc Q (w327204 h η β r w914655 x) := fun x => (w639965 x).some
  set s : ℝ := Real.sqrt (100 * sc.e * sc.T) with hs
  have hr1 := hN.w879364
  have w401770 : (w288658 β r : ℝ≥0) ≠ 0 := by
    unfold w288658; exact_mod_cast (show w021946 β r + 2 * r ≠ 0 by omega)
  have hc : ∀ l : Fin (w021946 β r + 1), (w288658 β r : ℝ≥0) * w398373 β r l = ((w021946 β r - l + r : ℕ) : ℝ≥0) := fun l => by
    unfold w398373; rw [mul_div_cancel₀ _ w401770]
  have hd : ∀ l : Fin (w021946 β r + 1),
      (((w021946 β r - (l : ℕ) : ℕ) : ℝ≥0) + 2 * r) * w279231 β r l = ((w021946 β r - l + r : ℕ) : ℝ≥0) := fun l => by
    unfold w279231; rw [mul_div_cancel₀]; positivity
  have w752278 : ∀ x : w386538 Φ β r,
      w623087 (w889322.smul ((w288658 β r : ℝ≥0) * w398373 β r x.2) (J x.1).tow223076.tow889322)
        (w889322.smul ((((w021946 β r - (x.2 : ℕ) : ℕ) : ℝ≥0)) + 2 * r) (w196975 x).tow223076.tow889322)
        (2 * (w288658 β r : ℝ) * s) := fun x X hX => by
    have hcd : ((w288658 β r : ℝ≥0) * w398373 β r x.2) • (w914655 x.1).w321324 h η =
        ((((w021946 β r - (x.2 : ℕ) : ℕ) : ℝ≥0)) + 2 * r) • w327204 h η β r w914655 x := by
      show _ = _ • (w279231 β r x.2 • _)
      rw [smul_smul, hc, hd]
    refine (w318257.w431797 (J x.1) (w196975 x) _ _ hcd hX).trans ?_
    have h1 : (((w288658 β r : ℝ≥0) * w398373 β r x.2 : ℝ≥0) : ℝ) ≤ w288658 β r := by
      rw [hc]; unfold w288658; push_cast; exact_mod_cast (show w021946 β r - (x.2 : ℕ) + r ≤ w021946 β r + 2 * r by omega)
    have h2 : ((((w021946 β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r : ℝ≥0) : ℝ) ≤ w288658 β r := by
      have h2' : ((w021946 β r - (x.2 : ℕ) : ℕ) : ℝ) + 2 * r ≤ (w288658 β r : ℝ) := by
        unfold w288658; exact_mod_cast (show w021946 β r - (x.2 : ℕ) + 2 * r ≤ w021946 β r + 2 * r by omega)
      simpa only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using h2'
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    nlinarith
  have hL : ∀ X : w131897 → w386538 Φ β r → ZMod Q, w369767 X →
      (w889322.smul (w288658 β r : ℝ≥0) (v640107 (β := β) (w889322.v361912 fun α => (J α).tow223076.tow889322))).Y X =
        (w889322.v361912 fun x : w386538 Φ β r =>
          w889322.smul ((w288658 β r : ℝ≥0) * w398373 β r x.2) (J x.1).tow223076.tow889322).Y X := fun X hX => by
    show (w288658 β r : ℝ≥0) • _ = _
    rw [w153456.w612773 _ X hX]
    show (w288658 β r : ℝ≥0) • w381257 Finset.univ _ = w381257 Finset.univ _
    rw [w883580.w024786]
    refine w660159 fun x _ => ?_
    show (w288658 β r : ℝ≥0) • (w398373 β r x.2 • _) = ((w288658 β r : ℝ≥0) * w398373 β r x.2) • _
    rw [mul_smul]
  have w032394 : 2 * s ≤ w648824.v670591 sc 1 := by
    have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
    have w404670 : (0 : ℝ) < sc.T := by linarith
    have he : sc.e ≤ sc.T ^ (-20 : ℝ) := hR.env.w350050.2.2
    have w297106 : (400 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (400 : ℝ) ≤ 10 ^ 3) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hR.env.w350050.1
    have key : 400 * sc.e * sc.T ≤ sc.T ^ (-(2 / 3) : ℝ) := by
      have w164070 : sc.T ^ (-20 : ℝ) * sc.T = sc.T ^ (-19 : ℝ) := by
        rw [show (-19 : ℝ) = -20 + 1 by norm_num, Real.rpow_add w404670, Real.rpow_one]
      have hsplit : sc.T ^ (-(2 / 3) : ℝ) = sc.T ^ (-19 : ℝ) * sc.T ^ (55 / 3 : ℝ) := by
        rw [← Real.rpow_add w404670]; norm_num
      have w619423 : sc.T ≤ sc.T ^ (55 / 3 : ℝ) := by
        calc sc.T = sc.T ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ sc.T ^ (55 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
      have hpos : 0 ≤ sc.T ^ (-19 : ℝ) := (Real.rpow_pos_of_pos w404670 _).le
      calc 400 * sc.e * sc.T ≤ 400 * (sc.T ^ (-20 : ℝ) * sc.T) := by
            have := sc.w126749; nlinarith
        _ = sc.T ^ (-19 : ℝ) * 400 := by rw [w164070]; ring
        _ ≤ sc.T ^ (-19 : ℝ) * sc.T ^ (55 / 3 : ℝ) := mul_le_mul_of_nonneg_left (w297106.trans w619423) hpos
        _ = _ := hsplit.symm
    have h2s : 2 * s = Real.sqrt (400 * sc.e * sc.T) := by
      have hA : (0 : ℝ) ≤ 100 * sc.e * sc.T := by have := sc.w126749; positivity
      rw [hs, show (400 : ℝ) * sc.e * sc.T = 2 ^ 2 * (100 * sc.e * sc.T) by ring,
        Real.sqrt_mul' (2 ^ 2) hA, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h2s]
    unfold w648824.v670591
    calc Real.sqrt (400 * sc.e * sc.T) ≤ Real.sqrt (sc.T ^ (-(2 / 3) : ℝ)) := Real.sqrt_le_sqrt key
      _ = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul w404670.le]; norm_num
  intro X hX
  rw [hL X hX]
  refine (v477383.w623087.v361912 w752278 X hX).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hρ : (0 : ℝ) ≤ w288658 β r := by positivity
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  rw [show (Fintype.card (w386538 Φ β r) : ℝ) * (2 * (w288658 β r : ℝ) * s) ^ 2 =
      (2 * (w288658 β r : ℝ) * s) ^ 2 * (Fintype.card (w386538 Φ β r) : ℝ) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hcard : 0 ≤ Real.sqrt (Fintype.card (w386538 Φ β r)) := Real.sqrt_nonneg _
  calc 2 * (w288658 β r : ℝ) * s * Real.sqrt (Fintype.card (w386538 Φ β r))
      = (w288658 β r : ℝ) * (2 * s) * Real.sqrt (Fintype.card (w386538 Φ β r)) := by ring
    _ ≤ (w288658 β r : ℝ) * w648824.v670591 sc 1 * Real.sqrt (Fintype.card (w386538 Φ β r)) := by gcongr

end w920300.v468098.w438565
