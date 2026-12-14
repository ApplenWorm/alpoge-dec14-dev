module

public import P.M91130

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.Base.w530041

open w883580 w357961 w357961.w080701 w903466 w920300.Filter

theorem w571668 (w779472 : ℕ) {κ m : ℕ} (𝓔 : Finset (w536022 κ m → ℤ)) (N : ℕ) [NeZero N] (hm : 1 ≤ m) (hκ : 1 ≤ κ)
    (w608516 : w604850 w779472 𝓔 N) :
    Real.log (Fintype.card (w799124 𝓔 N)) ≤
      κ * (m + 1) * (Real.log N + (w779472 + 2) * m + (w779472 + 2) * Real.log (κ * m)) := by
  obtain ⟨w713276, hinj, w700477⟩ := w608516
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have w169478 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have w428159 : (1 : ℝ) ≤ (κ : ℝ) * m := one_le_mul_of_one_le_of_one_le w169478 hm1
  have w656579 : (0 : ℝ) ≤ w779472 := Nat.cast_nonneg w779472
  set B : ℝ := (N : ℝ) * (w779472 : ℝ) ^ m * ((κ : ℝ) * m) ^ w779472 with w332491
  have hB0 : 0 ≤ B := by positivity
  set b : ℤ := ⌊B⌋ with w860044
  have w055743 : 0 ≤ b := Int.floor_nonneg.mpr hB0
  have w224255 : (b : ℝ) ≤ B := Int.floor_le B
  have w404674 : (0 : ℝ) ≤ b := by exact_mod_cast w055743
  let T : Finset (w536022 κ m → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-b) b
  have hmem : ∀ x, w877402 𝓔 N x ∈ T := by
    intro x
    rw [Fintype.mem_piFinset]
    intro α
    have h1 := abs_le.mp (w700477 x α)
    rw [Finset.mem_Icc]
    constructor
    · have h2 : -(w877402 𝓔 N x α) ≤ b := Int.le_floor.mpr (by push_cast; linarith [h1.1])
      omega
    · exact Int.le_floor.mpr h1.2
  have hcard : Fintype.card (w799124 𝓔 N) ≤ T.card := by
    have h := Fintype.card_le_of_injective (fun x => (⟨w877402 𝓔 N x, hmem x⟩ : T))
      (fun x y hxy => hinj (congrArg Subtype.val hxy))
    simpa using h
  have e2 : b + 1 - -b = 2 * b + 1 := by ring
  have w236722 : T.card = (2 * b + 1).toNat ^ (κ * (m + 1)) := by
    simp only [T, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin]
    rw [e2]
  have hcR : (Fintype.card (w799124 𝓔 N) : ℝ) ≤ (2 * (b : ℝ) + 1) ^ (κ * (m + 1)) := by
    have h1 : ((2 * b + 1).toNat : ℝ) = 2 * (b : ℝ) + 1 := by
      have h0 : ((2 * b + 1).toNat : ℤ) = 2 * b + 1 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast h0
    calc (Fintype.card (w799124 𝓔 N) : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hcard
      _ = ((2 * b + 1).toNat : ℝ) ^ (κ * (m + 1)) := by rw [w236722, Nat.cast_pow]
      _ = _ := by rw [h1]
  have hpos : (0 : ℝ) < Fintype.card (w799124 𝓔 N) := by
    have : Nonempty (w799124 𝓔 N) := by
      obtain ⟨e, he⟩ := w713276
      exact ⟨(⟨e, he⟩, fun _ => 0)⟩
    exact_mod_cast Fintype.card_pos
  have hb1 : (0 : ℝ) < 2 * (b : ℝ) + 1 := by linarith
  have w831488 : Real.log (Fintype.card (w799124 𝓔 N)) ≤ ((κ * (m + 1) : ℕ) : ℝ) * Real.log (2 * (b : ℝ) + 1) := by
    rw [← Real.log_pow]
    exact Real.log_le_log hpos hcR
  have hL2 : Real.log (2 * (b : ℝ) + 1) ≤ Real.log (2 * B + 1) :=
    Real.log_le_log hb1 (by linarith)
  have w166854 : B ≤ (N : ℝ) * ((w779472 : ℝ) + 1) ^ m * ((κ : ℝ) * m) ^ w779472 := by
    rw [w332491]
    gcongr <;> linarith
  have w722820 : (1 : ℝ) ≤ (N : ℝ) * ((w779472 : ℝ) + 1) ^ m * ((κ : ℝ) * m) ^ w779472 := by
    have h1 : (1 : ℝ) ≤ ((w779472 : ℝ) + 1) ^ m := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) ≤ ((κ : ℝ) * m) ^ w779472 := one_le_pow₀ w428159
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN1 h1) h2
  have w595136 : (N : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have w819175 : ((w779472 : ℝ) + 1) ^ m ≠ 0 := pow_ne_zero _ (ne_of_gt (by linarith))
  have hK0 : ((κ : ℝ) * m) ^ w779472 ≠ 0 := pow_ne_zero _ (ne_of_gt (by linarith))
  have w146394 : Real.log (3 * ((N : ℝ) * ((w779472 : ℝ) + 1) ^ m * ((κ : ℝ) * m) ^ w779472)) =
      Real.log 3 + Real.log N + m * Real.log ((w779472 : ℝ) + 1) + w779472 * Real.log ((κ : ℝ) * m) := by
    have e : 3 * ((N : ℝ) * ((w779472 : ℝ) + 1) ^ m * ((κ : ℝ) * m) ^ w779472) =
        3 * (N : ℝ) * ((w779472 : ℝ) + 1) ^ m * ((κ : ℝ) * m) ^ w779472 := by ring
    rw [e, Real.log_mul (mul_ne_zero (mul_ne_zero (by norm_num) w595136) w819175) hK0,
      Real.log_mul (mul_ne_zero (by norm_num) w595136) w819175, Real.log_mul (by norm_num) w595136,
      Real.log_pow, Real.log_pow]
  have w317100 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  have w980973 : Real.log ((w779472 : ℝ) + 1) ≤ w779472 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (w779472 : ℝ) + 1)
    linarith
  have w913212 : 0 ≤ Real.log ((κ : ℝ) * m) := Real.log_nonneg w428159
  have hS : Real.log (2 * B + 1) ≤ Real.log N + (w779472 + 2) * m + (w779472 + 2) * Real.log (κ * m) := by
    have h3 : Real.log (2 * B + 1) ≤
        Real.log (3 * ((N : ℝ) * ((w779472 : ℝ) + 1) ^ m * ((κ : ℝ) * m) ^ w779472)) :=
      Real.log_le_log (by linarith) (by linarith)
    have w618577 : (m : ℝ) * Real.log ((w779472 : ℝ) + 1) ≤ m * w779472 :=
      mul_le_mul_of_nonneg_left w980973 (by linarith)
    rw [w146394] at h3
    nlinarith [w618577, h3, w317100, hm1, w913212]
  have hK : (0 : ℝ) ≤ (κ : ℝ) * ((m : ℝ) + 1) := by positivity
  calc Real.log (Fintype.card (w799124 𝓔 N)) ≤ ((κ * (m + 1) : ℕ) : ℝ) * Real.log (2 * (b : ℝ) + 1) := w831488
    _ ≤ (κ : ℝ) * ((m : ℝ) + 1) * Real.log (2 * B + 1) := by
      push_cast
      exact mul_le_mul_of_nonneg_left hL2 hK
    _ ≤ _ := mul_le_mul_of_nonneg_left hS hK

end w920300.Base.w530041
