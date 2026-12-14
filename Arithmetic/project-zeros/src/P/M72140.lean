module
public import P.M98280
public import P.M11510
public import P.M94457
public import P.M22007
public import P.M97304
public import P.M59365

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857

def w121496 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U w683295 US zc : ℝ} {w914655 : Φ × Fin (r + 1) → w189047} {Q Q' : ℕ} [NeZero Q] [NeZero Q'] {R₀ : ℕ},
    v037641 h η β r k₀ → w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 →
    (∀ α j k, (w914655 α j k : ℝ) ≤ r * ((w914655 α j k : ℝ) - w914655 α (j + 1) k)) →
    (∀ α j k, w914655 α j k ≤ v599355.w929785 r η k₀ α.2 j k) → (∀ α j k, ¬ v599355.w864605 η k → w914655 α j k = 0) →
    (∀ α j k, v599355.w314079 η β k → w914655 α j k = v599355.v407895 r α.2 j k) →
    4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * Q' ≤ Q → sc.T ^ C ≤ Q' → w683295 ≤ Real.log Q → Real.log Q ≤ US → 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' →
    2 * Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
    w841399 h * w288658 β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ α : Φ × Fin (r + 1), w.w514595 sc Q ((w914655 α).w321324 h η),
      ∀ J' : ∀ x : w386538 Φ β r, w.w514595 sc Q' ((w459410 (β := β) h η w914655 x).w321324 h η),
        w623087 (w655082 h Q' R₀ (v640107 (β := β) (w889322.v361912 fun α => (J α).tow223076.tow889322)))
          (w889322.v361912 fun x => (J' x).tow223076.tow889322) ((C * w648824.v670591 sc 7 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (w386538 Φ β r)) + C * w648824.v670591 sc 7 + C / (w841399 h * w288658 β r))

namespace w536843

theorem w503970 {w : w883580.w178017} {Γ : Type} [Fintype Γ] {y y' y'' : w889322 w Γ} {e e' : ℝ} (h : w623087 y y' e)
    (h' : w623087 y' y'' e') : w623087 y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem w676589 {w : w883580.w178017} {Γ : Type} [Fintype Γ] {y y' : w889322 w Γ} {e : ℝ}
    (h : w623087 y (w889322.smul 1 y') e) : w623087 y y' e := fun X hX => by
  have h1 : (w889322.smul 1 y').Y X = y'.Y X := one_smul _ _
  have := h X hX
  rwa [h1] at this

theorem w095629 {sc : w816080} (w890153 : w648824.w841544 sc) : w648824.v670591 sc 5 ≤ 1 / 100 := by
  have hT : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) w890153.1
  have w715732 : (100 : ℝ) ≤ sc.T ^ (((243 : ℕ) : ℝ)⁻¹) := by
    have h1 : (100 : ℝ) ^ 243 ≤ sc.T := by
      refine le_trans ?_ w890153.1
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    have := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ (((243 : ℕ) : ℝ)⁻¹))
    rwa [Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)] at this
  unfold w648824.v670591
  rw [show -((1 / 3 : ℝ) ^ 5) = -(((243 : ℕ) : ℝ)⁻¹) by norm_num, Real.rpow_neg hT.le, one_div]
  exact inv_anti₀ (by norm_num) w715732

set_option maxHeartbeats 800000 in
theorem w313410 : ∃ c : ℕ, ∃ C : ℝ, ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {k₀ : ℤ} {Θ z lo U w683295 US zc : ℝ} {w914655 : Φ × Fin (r + 1) → w189047} {Q Q' : ℕ} [NeZero Q] [NeZero Q'] {R₀ : ℕ},
    v037641 h η β r k₀ → w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 →
    (∀ α j k, (w914655 α j k : ℝ) ≤ r * ((w914655 α j k : ℝ) - w914655 α (j + 1) k)) →
    (∀ α j k, w914655 α j k ≤ v599355.w929785 r η k₀ α.2 j k) → (∀ α j k, ¬ v599355.w864605 η k → w914655 α j k = 0) →
    (∀ α j k, v599355.w314079 η β k → w914655 α j k = v599355.v407895 r α.2 j k) →
    4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * Q' ≤ Q → sc.T ^ C ≤ Q' → w683295 ≤ Real.log Q → Real.log Q ≤ US →
    10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' → 2 * Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
    w841399 h * w288658 β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ α : Φ × Fin (r + 1), w.w514595 sc Q ((w914655 α).w321324 h η),
      ∀ J' : ∀ x : w386538 Φ β r, w.w514595 sc Q' ((w459410 (β := β) h η w914655 x).w321324 h η),
        w623087 (w655082 h Q' R₀ (v640107 (β := β) (w889322.v361912 fun α => (J α).tow223076.tow889322)))
          (w889322.v361912 fun x => (J' x).tow223076.tow889322) ((C * w648824.v670591 sc 5 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (w386538 Φ β r)) +
            C * w648824.v670591 sc 7 + C / (w841399 h * w288658 β r)) := by
  obtain ⟨w929975, hA⟩ := w438565.w549947
  obtain ⟨w010438, w450218, hB⟩ := w767571.v288850
  obtain ⟨cS, hS⟩ := w948924.v632250
  refine ⟨max w929975 (max w010438 cS), max w450218 0 + 100, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U w683295 US zc w914655 Q Q' _ _ R₀ hN hR hst hle w789783 w934990 w038899 w241268 w824960 w127002
    hq₀ w416815 hR₀ w541601 J J'
  have hRA := hR.mono (le_max_left w929975 (max w010438 cS))
  have w544230 := hR.mono ((le_max_left w010438 cS).trans (le_max_right w929975 (max w010438 cS)))
  have hRS := hR.mono ((le_max_right w010438 cS).trans (le_max_right w929975 (max w010438 cS)))
  obtain ⟨w369358, w421401, w449538, w528228, w251034, w133927, h2t, w337467⟩ := hS hN hRS.env hRS.w776342 hRS.w146718
  obtain ⟨w196975, w639965⟩ := hA hN hRA hst hle w789783 w824960 w127002 J
  have w890153 : w648824.w841544 sc := hR.env.w350050
  have w404670 : 0 < sc.T := lt_of_lt_of_le (by positivity) w890153.1
  have w119461 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := w127002.trans hR.w716809
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) w890153.1
  have w970897 : (0 : ℝ) < Q' := Nat.cast_pos.mpr (NeZero.pos Q')
  have w288916 : (Q' : ℝ) ≤ Q := by
    refine le_trans ?_ w038899
    have h4 : (1 : ℝ) ≤ 4 ^ w021946 β r := one_le_pow₀ (by norm_num)
    have w957931 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ w857782
    have hr1 : (1 : ℝ) ≤ (w021946 β r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (w021946 β r)]
    have h1 : (1 : ℝ) ≤ 4 ^ w021946 β r * ((w021946 β r : ℝ) + 1) * sc.T ^ 10 := by
      have := mul_le_mul h4 hr1 zero_le_one (by linarith)
      have := mul_le_mul this w957931 zero_le_one (by linarith)
      linarith
    nlinarith
  have w203211 : Real.log Q + Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := Real.log_le_log w970897 w288916
    linarith
  have hnm : (Fintype.card (w386538 Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hR.env.w219237
  have w846707 : 0 < Real.toNNReal (w841399 h * w288658 β r) := NNReal.coe_pos.mp (w404670.trans_le w421401)
  have w401770 : (0 : ℝ) < w288658 β r := Nat.cast_pos.mpr (by have := hN.w879364; unfold w288658; omega)
  have w832663 : 0 ≤ w841399 h * w288658 β r := mul_nonneg (by unfold w841399; linarith [hN.h_pos]) w401770.le
  have w167635 : w318935 w592841 (0, 1) := by
    refine ⟨by decide, fun v => ?_⟩
    fin_cases v <;> simp [w592841]
  have hnd : ∀ (i : Fin 3) (u : ℤ), (some (w592841 i) : v617641) = some u → |u| ≤ 2 := by
    intro i u hu
    obtain rfl := Option.some.inj hu
    fin_cases i <;> simp [w592841] <;> norm_num
  have w068746 : ∀ i : Fin 3, w623087 (w803705 (β := β) (some (w592841 i)) Q'
      (v640107 (β := β) (w889322.v361912 fun α => (J α).tow223076.tow889322)))
      (w889322.smul ((w288658 β r : ℝ≥0)⁻¹) (v173046.v493246 (fun _ : w386538 Φ β r => Q') (some (w592841 i)) (2 * r : ℝ≥0)
        (v173046.w782227 (2 * r : ℝ≥0) w196975)))
      ((((w288658 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((w288658 β r : ℝ) * w648824.v670591 sc 1 *
        Real.sqrt (Fintype.card (w386538 Φ β r)))) :=
    fun i => v477383.w623087.smul _ (v173046.w074270 (Φ := Φ × Fin (r + 1)) (r := w021946 β r) (q' := fun _ => Q')
      (some (w592841 i)) (2 * r : ℝ≥0) w639965)
  have w539097 := v477383.w623087.w482450 w073045 w167635 (by norm_num : 0 < 3) w846707 R₀ w068746
  have w853793 : ∀ (_ : Fin 3) (_ : w386538 Φ β r),
      (3 : ℝ) ^ w021946 β r * ((w021946 β r : ℝ) + 1) * (Q' : ℝ) * sc.T ^ 10 ≤ Q := by
    intro _ _
    refine le_trans ?_ w038899
    have w341115 : (3 : ℝ) ^ w021946 β r ≤ 4 ^ w021946 β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hp : 0 ≤ ((w021946 β r : ℝ) + 1) * (Q' : ℝ) * sc.T ^ 10 := by positivity
    nlinarith [w341115, hp]
  have w307251 : sc.G ^ 2 ≤ (R₀ : ℝ) / ((Real.toNNReal (w841399 h * w288658 β r) : ℝ≥0) : ℝ) := by
    rw [le_div_iff₀ (NNReal.coe_pos.mpr w846707), Real.coe_toNNReal _ w832663]
    linarith
  have w565682 := v173046.w673700 (k := 3) w890153 w073045 le_rfl (by push_cast; linarith) w167635
    ⟨fun i => by fin_cases i <;> simp [w592841] <;> linarith, by simp <;> linarith, by simp <;> linarith⟩
    (Real.toNNReal (w841399 h * w288658 β r)) w421401 w449538 R₀ w541601 w528228 (fun i => some (w592841 i)) hnd
    (fun _ => (w288658 β r : ℝ≥0)⁻¹) (fun _ => (2 * r : ℝ≥0)) (fun _ => w251034) (g := fun _ => w438565.w327204 h η β r w914655)
    (fun _ x => (w196975 x).w321324) (fun _ x => (w196975 x).le_one) hnm (Q := fun _ _ => Q) (fun _ _ => w119461)
    (fun _ => w196975) Q' w853793 hq₀ (o := w648824.v670591 sc 5) (w095629 w890153)
    (fun i => w963775.w186290 (v173046.w341179 w890153 (some (w592841 i)) (hnd i) (2 * r : ℝ≥0)
      ((w288658 β r : ℝ≥0)⁻¹) w251034 w196975 (fun _ => hq₀) (fun _ => w203211) hnm) w307251)
    1 (by rw [NNReal.coe_one]; linarith) (a' := fun x => (w459410 (β := β) h η w914655 x).w321324 h η)
    (fun x => (J' x).w321324) (fun x => (J' x).le_one) J' _ (hB hN w544230 hst hle w789783)
  have hfin := w503970 w539097 (w676589 w565682)
  intro X hX
  refine (hfin X hX).trans ?_
  have w353376 : (((w288658 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (w288658 β r : ℝ) = 1 := by
    rw [NNReal.coe_inv, NNReal.coe_natCast]
    exact inv_mul_cancel₀ w401770.ne'
  have w646646 : (0 : ℝ) ≤ Real.sqrt (Fintype.card (w386538 Φ β r)) := Real.sqrt_nonneg _
  have hs : 0 ≤ η * Real.sqrt (r * Θ) := mul_nonneg hN.w890138.le (Real.sqrt_nonneg _)
  have hCB : w450218 ≤ max w450218 0 := le_max_left _ _
  have w759814 : 0 ≤ max w450218 0 := le_max_right _ _
  have a0 : (((w288658 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((w288658 β r : ℝ) * w648824.v670591 sc 1 *
      Real.sqrt (Fintype.card (w386538 Φ β r))) = w648824.v670591 sc 1 * Real.sqrt (Fintype.card (w386538 Φ β r)) := by
    rw [← mul_assoc, ← mul_assoc, w353376, one_mul]
  have a1 := mul_le_mul_of_nonneg_right w133927 w646646
  have a3 := mul_le_mul_of_nonneg_right hCB (mul_nonneg w337467 w646646)
  have w560602 := mul_le_mul_of_nonneg_right hCB (mul_nonneg hs w646646)
  have w531508 := mul_nonneg hs w646646
  have w142267 := mul_nonneg w759814 (mul_nonneg w337467 w646646)
  have a7 : 0 ≤ (max w450218 0 + 100) / (w841399 h * w288658 β r) := div_nonneg (by linarith) w832663
  have a2 := mul_nonneg w337467 w646646
  have w606059 := mul_nonneg w759814 (mul_nonneg hs w646646)
  have w890578 : w648824.v670591 sc 5 ≤ w648824.v670591 sc 7 := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w955566 := mul_nonneg w759814 (w337467.trans w890578)
  rw [a0]
  linarith [a1, a2, a3, w560602, w531508, w142267, w606059, a7, w955566, h2t, w890578, w337467]

end w536843

theorem w308052 : w121496 := by
  obtain ⟨c, C, hC⟩ := w536843.w313410
  refine ⟨c, max C 0, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U w683295 US zc w914655 Q Q' _ _ R₀ hN hR hst hle w789783 w054873 w038899 w082438 w824960 w127002
    hq₀ w416815 hR₀ w541601 J J' X hX
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hR.env.w350050.1
  have w890578 : w648824.v670591 sc 5 ≤ w648824.v670591 sc 7 := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w337467 : 0 ≤ w648824.v670591 sc 5 := Real.rpow_nonneg (by linarith) _
  have w832663 : 0 ≤ w841399 h * w288658 β r := mul_nonneg (by unfold w841399; linarith [hN.h_pos]) (Nat.cast_nonneg _)
  refine (hC hN hR hst hle w789783 w054873 w038899 ((Real.rpow_le_rpow_of_exponent_le w857782 (le_max_left _ _)).trans w082438) w824960 w127002 hq₀ w416815 hR₀ w541601 J J' X hX).trans ?_
  have hM : 0 ≤ Real.sqrt (Fintype.card (w386538 Φ β r)) := Real.sqrt_nonneg _
  have hs : 0 ≤ η * Real.sqrt (r * Θ) := mul_nonneg hN.w890138.le (Real.sqrt_nonneg _)
  have w906346 : C ≤ max C 0 := le_max_left _ _
  have w557209 : 0 ≤ max C 0 := le_max_right _ _
  have w747348 : C * w648824.v670591 sc 5 ≤ max C 0 * w648824.v670591 sc 7 :=
    (mul_le_mul_of_nonneg_right w906346 w337467).trans (mul_le_mul_of_nonneg_left w890578 w557209)
  have w583709 : C * η * Real.sqrt (r * Θ) ≤ max C 0 * η * Real.sqrt (r * Θ) := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right w906346 hs
  have w462446 : C / (w841399 h * w288658 β r) ≤ max C 0 / (w841399 h * w288658 β r) := div_le_div_of_nonneg_right w906346 w832663
  have w810668 : 0 ≤ max C 0 * w648824.v670591 sc 7 := mul_nonneg w557209 (w337467.trans w890578)
  have w623347 := mul_le_mul_of_nonneg_right (add_le_add w747348 w583709) hM
  have w355749 : C * w648824.v670591 sc 7 ≤ max C 0 * w648824.v670591 sc 7 := mul_le_mul_of_nonneg_right w906346 (w337467.trans w890578)
  linarith

end w920300.v468098
