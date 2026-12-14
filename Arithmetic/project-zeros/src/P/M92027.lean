module
public import P.M04769
public import P.M52460

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w784141.w851196

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498

theorem w247870 {w : w178017} {sc : w816080} {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    {f : Λ → ℤ → ℕ} {e : ℕ → ℕ} {E ρ o ε lo U δ E' ρ' o' ε' U' δ' : ℝ} (hh : 0 ≤ h) (hE : E ≤ E')
    (hρ : ρ ≤ ρ') (ho : o ≤ o') (hε : ε ≤ ε') (hU : U' ≤ U) (hδ : δ ≤ δ')
    (hL : w996456 w sc h η m f e E ρ o ε lo U δ) : w996456 w sc h η m f e E' ρ' o' ε' lo U' δ' := by
  obtain ⟨S, hS⟩ := hL
  have hD : w330231 h η m f e E ≤ w330231 h η m f e E' := by
    unfold w330231
    have : h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) * E ≤ h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) * E' :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    linarith
  have hR : ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1))) ≤ ρ' * Real.sqrt (Fintype.card (Λ × Fin (m + 1))) :=
    mul_le_mul_of_nonneg_right hρ (Real.sqrt_nonneg _)
  obtain ⟨S', hy⟩ := v568754.mono hD hR ho hε S
  refine ⟨S', ?_⟩
  rw [hy]
  exact w004620 hU hδ hS

theorem w382533 {ϑ : ℝ} (w370961 : 0 < ϑ) (X Y : ℝ) : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → X ≤ x ∧ Y ≤ x ^ ϑ := by
  refine ⟨max X (max 1 ((max Y 1) ^ ϑ⁻¹)), fun x hx => ⟨le_trans (le_max_left _ _) hx, ?_⟩⟩
  have w722820 : (0 : ℝ) ≤ max Y 1 := le_trans zero_le_one (le_max_right _ _)
  have h1 : (max Y 1) ^ ϑ⁻¹ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have h0 : 0 ≤ (max Y 1) ^ ϑ⁻¹ := Real.rpow_nonneg w722820 _
  calc Y ≤ max Y 1 := le_max_left _ _
    _ = ((max Y 1) ^ ϑ⁻¹) ^ ϑ := (Real.rpow_inv_rpow w722820 w370961.ne').symm
    _ ≤ x ^ ϑ := Real.rpow_le_rpow h0 h1 w370961.le

theorem w368282 {n : ℕ} {w328809 : ℝ} (hn : 1 ≤ n) (hC : 0 ≤ w328809) :
    1 ≤ ⌈((n : ℝ) ^ (-w328809))⁻¹ ^ 2⌉₊ ∧ (⌈((n : ℝ) ^ (-w328809))⁻¹ ^ 2⌉₊ : ℝ) ≤ 2 * (n : ℝ) ^ (2 * w328809) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have w143865 : (0 : ℝ) ≤ n := by linarith
  have he : ((n : ℝ) ^ (-w328809))⁻¹ ^ 2 = (n : ℝ) ^ (2 * w328809) := by
    rw [Real.rpow_neg w143865, inv_inv, ← Real.rpow_natCast, ← Real.rpow_mul w143865]
    congr 1; push_cast; ring
  have w112245 : (1 : ℝ) ≤ (n : ℝ) ^ (2 * w328809) := Real.one_le_rpow hn1 (by positivity)
  rw [he]
  refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne', ?_⟩
  have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (n : ℝ) ^ (2 * w328809) by linarith)
  linarith

theorem w909197 {n P : ℕ} (hn : 2 ≤ n) (hP : 1 ≤ P) :
    (n : ℝ) ^ P ≤ 2 ^ Nat.clog 2 (n ^ P) ∧ (2 : ℝ) ^ Nat.clog 2 (n ^ P) ≤ 2 * (n : ℝ) ^ P := by
  have h1 : n ^ P ≤ 2 ^ Nat.clog 2 (n ^ P) := Nat.le_pow_clog (by norm_num) _
  have w683593 : 1 < n ^ P := Nat.one_lt_pow (by omega) (by omega)
  have h2 : 2 ^ (Nat.clog 2 (n ^ P)).pred < n ^ P := Nat.pow_pred_clog_lt_self (by norm_num) w683593
  have hc : 0 < Nat.clog 2 (n ^ P) := Nat.clog_pos (by norm_num) w683593
  have h3 : 2 ^ Nat.clog 2 (n ^ P) ≤ 2 * n ^ P := by
    have e : 2 ^ Nat.clog 2 (n ^ P) = 2 * 2 ^ (Nat.clog 2 (n ^ P)).pred := by
      rw [← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos hc).symm
    rw [e]
    exact Nat.mul_le_mul_left 2 h2.le
  constructor
  · exact_mod_cast h1
  · exact_mod_cast h3

theorem w883427 {n : ℕ} {w328809 η : ℝ} (hn : 1 ≤ n) (hC : 0 ≤ w328809) (hη : 0 < η) (w387727 : η ≤ 1) :
    ⌊Real.log ((n : ℝ) ^ (-w328809)) / η⌋ ≤ 0 ∧
      Real.exp (-(((⌊Real.log ((n : ℝ) ^ (-w328809)) / η⌋ : ℤ) : ℝ) * η)) ≤ Real.exp 1 * (n : ℝ) ^ w328809 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have w143865 : (0 : ℝ) < n := by linarith
  have hl : Real.log ((n : ℝ) ^ (-w328809)) = -(w328809 * Real.log n) := by
    rw [Real.log_rpow w143865]; ring
  have hL : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  rw [hl]
  constructor
  · apply Int.floor_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hη.le
  · have hf := Int.lt_floor_add_one (-(w328809 * Real.log n) / η)
    have h1 : -((⌊-(w328809 * Real.log n) / η⌋ : ℝ) * η) < w328809 * Real.log n + η := by
      have := mul_lt_mul_of_pos_right hf hη
      rw [add_mul, div_mul_cancel₀ _ hη.ne'] at this
      linarith
    calc Real.exp (-((⌊-(w328809 * Real.log n) / η⌋ : ℝ) * η)) ≤ Real.exp (w328809 * Real.log n + 1) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp 1 * (n : ℝ) ^ w328809 := by
          rw [Real.exp_add, Real.rpow_def_of_pos w143865, mul_comm (Real.log _) w328809]; ring

theorem v050269 {K C' : ℝ} {n : ℕ} (hK : 1 ≤ K) (hC' : 0 < C') (hn : 1 ≤ n) (hL : 1 ≤ Real.log n) :
    K * (C' * (n : ℝ) ^ 2 * Real.log n + n * (C' * n * Real.log n) + n) ≤
        max 6 (K * (2 * C' + 1)) * n ^ 2 * Real.log n ∧
      ((6 * n : ℕ) : ℝ) ≤ max 6 (K * (2 * C' + 1)) * n * Real.log n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm1 : K * (2 * C' + 1) ≤ max 6 (K * (2 * C' + 1)) := le_max_right _ _
  have w304552 : (6 : ℝ) ≤ max 6 (K * (2 * C' + 1)) := le_max_left _ _
  have h0 : 0 ≤ (n : ℝ) ^ 2 * Real.log n := mul_nonneg (by positivity) (by linarith)
  have w607361 : (n : ℝ) ≤ n ^ 2 * Real.log n := by nlinarith
  constructor
  · calc K * (C' * (n : ℝ) ^ 2 * Real.log n + n * (C' * n * Real.log n) + n)
          = K * (2 * C') * (n ^ 2 * Real.log n) + K * n := by ring
      _ ≤ K * (2 * C') * (n ^ 2 * Real.log n) + K * (n ^ 2 * Real.log n) := by nlinarith
      _ = K * (2 * C' + 1) * (n ^ 2 * Real.log n) := by ring
      _ ≤ max 6 (K * (2 * C' + 1)) * (n ^ 2 * Real.log n) := mul_le_mul_of_nonneg_right hm1 h0
      _ = _ := by ring
  · push_cast
    have w911673 : (6 : ℝ) * n ≤ 6 * n * Real.log n := by nlinarith
    have h7 : 0 ≤ (n : ℝ) * Real.log n := mul_nonneg (by linarith) (by linarith)
    nlinarith

end w920300.v468098.w784141.w851196
