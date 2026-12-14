module
public import P.M09839
public import P.M16458
public import P.M97304
public import P.M07945
public import P.M59365

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w975962

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.v468098 w920300.v468098.w137839

theorem w184003 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U w683295 US zc : ℝ} {w272274 Q : ℕ} [NeZero w272274] [NeZero Q],
    v037641 h η β r k₀ → w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 → w923560 β r sc w683295 US w272274 Q →
    ∀ (J : ∀ x : w386538 Φ β r, w.w514595 sc w272274 ((w772776 (Φ := Φ) (β := β) (r := r) h η k₀ x).w321324 h η))
      (w196975 : ∀ x : w386538 Φ β r, w.w514595 sc w272274 (w763547 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))),
      w623087 (w889322.smul (w288658 β r : ℝ≥0) (w889322.v361912 fun x => (J x).tow223076.tow889322)) (v173046.w782227 (2 * r : ℝ≥0) w196975)
          ((w288658 β r : ℝ) * w648824.v670591 sc 1 * Real.sqrt (Fintype.card (w386538 Φ β r))) →
      ∀ i : Fin 3, w790130 (w803705 (Φ := Φ) (β := β) (r := r) (some (w592841 i)) Q
        (w889322.v361912 fun x => (J x).tow223076.tow889322)) (sc.G ^ 2) (2 * w648824.v670591 sc 5) := by
  refine ⟨2000, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U w683295 US zc w272274 Q _ _ hN hR hS J w196975 w752278 i
  have hT := hR.env.w350050
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w404670 : (0 : ℝ) ≤ sc.T := by linarith
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.w879364
  have hβ := hN.w751549
  have w054397 := hN.w496059
  have w146931 : (0 : ℝ) ≤ w021946 β r := Nat.cast_nonneg _
  have w498171 : 1200 * (r : ℝ) ≤ w021946 β r := by
    have hc : 60 * (r : ℝ) / β ≤ w021946 β r := Nat.le_ceil _
    have h1 : 1200 * (r : ℝ) ≤ 60 * r / β := by
      rw [le_div_iff₀ hβ]
      nlinarith
    linarith
  have w083854 : (1 : ℝ) ≤ w288658 β r := by
    unfold w288658
    push_cast
    linarith
  have w423507 : (w021946 β r : ℝ) ≤ Θ := hR.w776342
  have w671688 : Θ ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have w922221 : 0 ≤ Θ := le_trans w146931 w423507
    have h1 : Θ ^ 2000 ≤ sc.T := hR.env.w412723
    calc Θ = (Θ ^ 2000) ^ (((2000 : ℕ) : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast w922221 (by norm_num)).symm
      _ ≤ sc.T ^ (((2000 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg w922221 _) h1 (by positivity)
      _ = sc.T ^ (1 / 2000 : ℝ) := by norm_num
  have w874173 : (3 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h0 : (3 : ℝ) ^ 2000 ≤ 10 ^ 5000 :=
      le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (3 : ℝ) ≤ 10) 2000)
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h1 : (3 : ℝ) ^ 2000 ≤ sc.T := le_trans h0 hT.1
    calc (3 : ℝ) = ((3 : ℝ) ^ 2000) ^ (((2000 : ℕ) : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)).symm
      _ ≤ sc.T ^ (((2000 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = sc.T ^ (1 / 2000 : ℝ) := by norm_num
  have w344415 : sc.T ^ (1 / 1000 : ℝ) = sc.T ^ (1 / 2000 : ℝ) * sc.T ^ (1 / 2000 : ℝ) := by
    rw [← Real.rpow_add (by linarith)]
    norm_num
  have hρ : (((w288658 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) + (w021946 β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hinv : (((w288658 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by
      rw [NNReal.coe_inv, NNReal.coe_natCast]
      exact inv_le_one_of_one_le₀ w083854
    have w492960 : ((2 * r : ℝ≥0) : ℝ) = 2 * r := by push_cast; ring
    rw [w492960, w344415]
    have hss := mul_le_mul_of_nonneg_right w874173 (le_trans (by norm_num) w874173)
    linarith
  have w573381 : ∀ u : ℤ, some (w592841 i) = some u → |u| ≤ 2 := by
    intro u hu
    cases hu
    fin_cases i <;> simp [w592841]
  have hQ' : ∀ _α : w386538 Φ β r, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * (Q : ℝ) := by
    intro _
    have h1 := hS.2.2.2.2
    have w979665 : 0 ≤ sc.τ * (Q : ℝ) := mul_nonneg sc.w282656.le (Nat.cast_nonneg _)
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hy | hy
    · have w414016 : sc.T ≤ sc.T ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left     w414016 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) hy)
      linarith
    · nlinarith
  have w332728 : (0 : ℝ) < Q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
  have w227398 : (Q : ℝ) ≤ w272274 := by
    have a1 : (1 : ℝ) ≤ 4 ^ w021946 β r := one_le_pow₀ (by norm_num)
    have a2 : (1 : ℝ) ≤ (w021946 β r : ℝ) + 1 := by linarith
    have a3 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ w857782
    have hk := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a1 a2) a3
    exact le_trans (le_mul_of_one_le_left w332728.le hk) hS.1
  have w463900 : ∀ _α : w386538 Φ β r, Real.log w272274 + Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := fun _ => by
    linarith [hS.2.2.2.1, Real.log_le_log w332728 w227398]
  have hnm : (Fintype.card (w386538 Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans hR.card_le (Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num))
  have hE := v173046.w341179 (Φ := Φ × Fin (r + 1)) (r := w021946 β r) (Q := fun _ => w272274) (Q' := fun _ => Q) hT
    (some (w592841 i)) w573381 (2 * r : ℝ≥0) ((w288658 β r : ℝ≥0)⁻¹) hρ w196975 hQ' w463900 hnm
  have hn1 := v173046.w074270 (q' := fun _ : w386538 Φ β r => Q) (some (w592841 i)) (2 * r : ℝ≥0) w752278
  have hn2 := v477383.w623087.smul ((w288658 β r : ℝ≥0)⁻¹) hn1
  have w234552 : Real.sqrt (Fintype.card (w386538 Φ β r)) ≤ sc.T ^ (1 / 200000 : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hR.card_le
    rw [Real.sqrt_eq_rpow (sc.T ^ (1 / 100000 : ℝ)), ← Real.rpow_mul w404670] at h1
    calc Real.sqrt (Fintype.card (w386538 Φ β r)) ≤ sc.T ^ ((1 / 100000 : ℝ) * (1 / 2)) := h1
      _ = sc.T ^ (1 / 200000 : ℝ) := by norm_num
  have w032394 : w648824.v670591 sc 1 * Real.sqrt (Fintype.card (w386538 Φ β r)) ≤ w648824.v670591 sc 5 := by
    unfold w648824.v670591
    calc sc.T ^ (-((1 / 3 : ℝ) ^ 1)) * Real.sqrt (Fintype.card (w386538 Φ β r))
        ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 1)) * sc.T ^ (1 / 200000 : ℝ) :=
          mul_le_mul_of_nonneg_left w234552 (Real.rpow_nonneg w404670 _)
      _ = sc.T ^ (-((1 / 3 : ℝ) ^ 1) + 1 / 200000) := (Real.rpow_add (by linarith) _ _).symm
      _ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w651705 : (((w288658 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((w288658 β r : ℝ) * w648824.v670591 sc 1 *
      Real.sqrt (Fintype.card (w386538 Φ β r))) = w648824.v670591 sc 1 * Real.sqrt (Fintype.card (w386538 Φ β r)) := by
    rw [NNReal.coe_inv, NNReal.coe_natCast]
    field_simp
  intro X hX
  obtain ⟨u, hu, hdu⟩ := hE X hX
  refine ⟨u, hu, ?_⟩
  have hd := hn2 X hX
  rw [w651705] at hd
  calc dist u ((w803705 (Φ := Φ) (β := β) (r := r) (some (w592841 i)) Q (w889322.v361912 fun x => (J x).tow223076.tow889322)).Y X)
      ≤ dist u ((w889322.smul ((w288658 β r : ℝ≥0)⁻¹) (v173046.v493246 (fun _ : w386538 Φ β r => Q) (some (w592841 i)) (2 * r : ℝ≥0)
          (v173046.w782227 (2 * r : ℝ≥0) w196975))).Y X) +
        dist ((w889322.smul ((w288658 β r : ℝ≥0)⁻¹) (v173046.v493246 (fun _ : w386538 Φ β r => Q) (some (w592841 i)) (2 * r : ℝ≥0)
          (v173046.w782227 (2 * r : ℝ≥0) w196975))).Y X)
          ((w803705 (Φ := Φ) (β := β) (r := r) (some (w592841 i)) Q (w889322.v361912 fun x => (J x).tow223076.tow889322)).Y X) :=
        dist_triangle _ _ _
    _ ≤ w648824.v670591 sc 5 + w648824.v670591 sc 5 := by
        rw [dist_comm] at hd
        exact add_le_add hdu (le_trans hd w032394)
    _ = 2 * w648824.v670591 sc 5 := by ring

end w920300.v468098.w975962
