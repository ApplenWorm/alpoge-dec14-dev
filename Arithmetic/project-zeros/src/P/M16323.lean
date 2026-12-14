module
public import P.M09698

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w268293

open w883580 w357961 w357961.w080701 w357961.w080701.w063112 w903466 w920300.w047857 w920300.Filter

theorem w577884 {Γ : Type} [Fintype Γ] {Z : w131897 → Γ} (h : Loc Z) :
    H Z ≤ Real.log (Fintype.card Γ) := by
  obtain ⟨I, hI⟩ := h
  rw [w507745 hI]
  exact w932335.w340130 _

theorem w197978 (w223642 : ℝ) :
    ((Finset.Icc (-⌊w223642⌋) ⌊w223642⌋).card : ℝ) ≤ 2 * max w223642 0 + 1 := by
  rw [Int.card_Icc]
  rcases le_or_gt 0 ⌊w223642⌋ with hF | hF
  · have e : (((⌊w223642⌋ + 1 - -⌊w223642⌋).toNat : ℕ) : ℤ) = 2 * ⌊w223642⌋ + 1 := by
      rw [Int.toNat_of_nonneg (by omega)]; ring
    have e' : (((⌊w223642⌋ + 1 - -⌊w223642⌋).toNat : ℕ) : ℝ) = 2 * (⌊w223642⌋ : ℝ) + 1 := by
      rw [← Int.cast_natCast, e]; push_cast; ring
    rw [e']
    have h1 := Int.floor_le w223642
    have h2 := le_max_left w223642 0
    linarith
  · rw [Int.toNat_eq_zero.mpr (by omega)]
    simp only [Nat.cast_zero]
    have := le_max_right w223642 0
    linarith

theorem w903680 (w223642 Θ : ℝ) (w463900 : Real.log w223642 ≤ Θ ^ 2) :
    Real.log (2 * max w223642 0 + 1) ≤ Θ ^ 2 + 2 := by
  have hΘ := sq_nonneg Θ
  rcases le_or_gt w223642 1 with h1 | h1
  · have h0 := le_max_right w223642 0
    have hpos : 0 < 2 * max w223642 0 + 1 := by linarith
    have hle : max w223642 0 ≤ 1 := max_le h1 zero_le_one
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  · have hm : max w223642 0 = w223642 := max_eq_left (by linarith)
    rw [hm]
    have w221876 : 0 < w223642 := by linarith
    have h3 : 2 * w223642 + 1 ≤ 3 * w223642 := by linarith
    have h4 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    calc Real.log (2 * w223642 + 1) ≤ Real.log (3 * w223642) := Real.log_le_log (by linarith) h3
      _ = Real.log 3 + Real.log w223642 := Real.log_mul (by norm_num) w221876.ne'
      _ ≤ Θ ^ 2 + 2 := by linarith

theorem w112297 {κ m N : ℕ} [NeZero N] (𝓔 : Finset (w536022 κ m → ℤ))
    (hinj : Function.Injective (w877402 𝓔 N)) (w223642 : ℝ) (hR : ∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) :
    Fintype.card (w799124 𝓔 N) ≤ (Finset.Icc (-⌊w223642⌋) ⌊w223642⌋).card ^ (κ * (m + 1)) := by
  classical
  have hmem : ∀ x α, w877402 𝓔 N x α ∈ Finset.Icc (-⌊w223642⌋) ⌊w223642⌋ := by
    intro x α
    have h := abs_le.mp (hR x α)
    rw [Finset.mem_Icc]
    constructor
    · have h' : ((-w877402 𝓔 N x α : ℤ) : ℝ) ≤ w223642 := by push_cast; linarith [h.1]
      have := Int.le_floor.mpr h'
      omega
    · exact Int.le_floor.mpr h.2
  let g : w799124 𝓔 N → (w536022 κ m → ↥(Finset.Icc (-⌊w223642⌋) ⌊w223642⌋)) := fun x α => ⟨w877402 𝓔 N x α, hmem x α⟩
  have hg : Function.Injective g := by
    intro x y hxy
    apply hinj
    funext α
    exact congrArg Subtype.val (congrFun hxy α)
  calc Fintype.card (w799124 𝓔 N) ≤ Fintype.card (w536022 κ m → ↥(Finset.Icc (-⌊w223642⌋) ⌊w223642⌋)) :=
        Fintype.card_le_of_injective g hg
    _ = (Finset.Icc (-⌊w223642⌋) ⌊w223642⌋).card ^ (κ * (m + 1)) := by
        rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

theorem w536605 : ∃ c : ℕ, ∀ (C : ℕ) (sc : w816080) (g : w566519) (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0)
    (i₀ kl w202795 : ℕ), w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795 →
    ∀ 𝓔 : Finset (w536022 κ m → ℤ), Function.Injective (w877402 𝓔 N) →
    ∀ w223642 : ℝ, (∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) → Real.log w223642 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
      (∀ Z : w131897 → w799124 𝓔 N, Loc Z → H Z ≤ sc.T ^ (1 / 900 : ℝ)) ∧
      (∀ Z : w131897 → w231710 (κ := κ) Q, Loc Z → H Z ≤ sc.T ^ (1 / 900 : ℝ)) := by
  refine ⟨18000, ?_⟩
  intro C sc g ε Θ r κ m N _ ϖ i₀ kl w202795 hS 𝓔 hinj w223642 hR w463900 Q _ hQ
  have hΘ : (100 : ℝ) ≤ Θ := hS.w076532
  have hT : Θ ^ 18000 ≤ sc.T := hS.w241964
  have w404670 : 0 ≤ sc.T := le_trans (by norm_num) sc.w487912
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = sc.T ^ ((1 : ℝ) / 9000) := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have w573712 : Θ ^ 2 ≤ u := by
    have h1 : ((Θ ^ 2) ^ (9000 : ℕ)) ^ (((9000 : ℕ) : ℝ)⁻¹) = Θ ^ 2 :=
      Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    have h2 : ((Θ ^ 2) ^ (9000 : ℕ)) ^ (((9000 : ℕ) : ℝ)⁻¹) ≤ sc.T ^ (((9000 : ℕ) : ℝ)⁻¹) :=
      Real.rpow_le_rpow (by positivity)
        (by calc (Θ ^ 2) ^ (9000 : ℕ) = Θ ^ 18000 := by ring
              _ ≤ sc.T := hT) (by positivity)
    rw [h1] at h2
    rw [hu]
    convert h2 using 2
    norm_num
  have hu1 : 1 ≤ u := le_trans (by nlinarith) w573712
  have w237901 : sc.T ^ (1 / 900 : ℝ) = u ^ 10 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul w404670]; norm_num
  have w850987 : sc.T ^ (1 / 1000 : ℝ) = u ^ 9 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul w404670]; norm_num
  have hK : ((κ * (m + 1) : ℕ) : ℝ) ≤ Θ * (Θ + 1) := by
    push_cast
    have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.w340158) hS.r_le
    exact mul_le_mul hS.w823281 (by linarith) (by positivity) (by linarith)
  refine ⟨fun Z w512847 => ?_, fun Z w512847 => ?_⟩
  · refine (w577884 w512847).trans ?_
    rw [w237901]
    have hB := w197978 w223642
    have hc := w112297 𝓔 hinj w223642 hR
    have w894817 := w903680 w223642 Θ w463900
    have w922215 : Real.log (Fintype.card (w799124 𝓔 N)) ≤ ((κ * (m + 1) : ℕ) : ℝ) * (Θ ^ 2 + 2) := by
      rcases Nat.eq_zero_or_pos (Fintype.card (w799124 𝓔 N)) with h0 | h0
      · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
      · have hcR : (Fintype.card (w799124 𝓔 N) : ℝ) ≤ (2 * max w223642 0 + 1) ^ (κ * (m + 1)) := by
          calc (Fintype.card (w799124 𝓔 N) : ℝ)
              ≤ (((Finset.Icc (-⌊w223642⌋) ⌊w223642⌋).card ^ (κ * (m + 1)) : ℕ) : ℝ) := by exact_mod_cast hc
            _ = ((Finset.Icc (-⌊w223642⌋) ⌊w223642⌋).card : ℝ) ^ (κ * (m + 1)) := by push_cast; ring
            _ ≤ _ := pow_le_pow_left₀ (by positivity) hB _
        calc Real.log (Fintype.card (w799124 𝓔 N)) ≤ Real.log ((2 * max w223642 0 + 1) ^ (κ * (m + 1))) :=
              Real.log_le_log (by exact_mod_cast h0) hcR
          _ = ((κ * (m + 1) : ℕ) : ℝ) * Real.log (2 * max w223642 0 + 1) := Real.log_pow _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left w894817 (by positivity)
    have ha : Θ + 1 ≤ Θ ^ 2 := by nlinarith
    have hb : Θ ^ 2 + 2 ≤ Θ ^ 3 := by nlinarith
    calc Real.log (Fintype.card (w799124 𝓔 N)) ≤ ((κ * (m + 1) : ℕ) : ℝ) * (Θ ^ 2 + 2) := w922215
      _ ≤ Θ * (Θ + 1) * (Θ ^ 2 + 2) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ ≤ Θ * Θ ^ 2 * Θ ^ 3 := by gcongr
      _ = (Θ ^ 2) ^ 3 := by ring
      _ ≤ u ^ 3 := pow_le_pow_left₀ (by positivity) w573712 3
      _ ≤ u ^ 10 := pow_le_pow_right₀ hu1 (by norm_num)
  · refine (w577884 w512847).trans ?_
    rw [w237901]
    have hcard : (Fintype.card (w231710 (κ := κ) Q) : ℝ) = ∏ α : w536022 κ m, (Q α.2 : ℝ) := by
      rw [Fintype.card_pi]; push_cast; simp only [ZMod.card]
    rw [hcard, Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α.2)))]
    have w746734 : 0 ≤ u ^ 9 := pow_nonneg hu0 9
    have hsum : ∑ α : w536022 κ m, Real.log (Q α.2) ≤ ((κ * (m + 1) : ℕ) : ℝ) * (u ^ 9 / 2) := by
      have := Finset.sum_le_card_nsmul (Finset.univ : Finset (w536022 κ m)) (fun α => Real.log (Q α.2))
        (u ^ 9 / 2) (fun α _ => by have := hQ α.2; rwa [w850987] at this)
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul] at this
      exact_mod_cast this
    have w650868 : 0 ≤ Θ - 1 := by linarith
    have w423507 : 0 ≤ Θ := by linarith
    calc _ ≤ ((κ * (m + 1) : ℕ) : ℝ) * (u ^ 9 / 2) := hsum
      _ ≤ Θ * (Θ + 1) * (u ^ 9 / 2) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ ≤ Θ ^ 2 * u ^ 9 := by nlinarith [mul_nonneg (mul_nonneg w746734 w423507) w650868]
      _ ≤ u * u ^ 9 := mul_le_mul_of_nonneg_right w573712 w746734
      _ = u ^ 10 := by ring

end w920300.Filter.w268293
