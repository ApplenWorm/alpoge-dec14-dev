module
public import P.M09698

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w331165

open w883580 w357961 w357961.w080701

theorem w321104 {κ m N : ℕ} [NeZero N] {𝓔 : Finset (w536022 κ m → ℤ)} (hinj : Function.Injective (w877402 𝓔 N))
    {w223642 : ℝ} (h1 : 1 ≤ w223642) (hR : ∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) (X : w131897 → w799124 𝓔 N) (hX : w369767 X) :
    H X ≤ κ * (m + 1) * Real.log (3 * w223642) := by
  classical
  rw [hX.H]
  set F : ℤ := ⌊w223642⌋ with hF
  have hF0 : (0 : ℤ) ≤ F := Int.floor_nonneg.mpr (by linarith)
  have w736285 : (F : ℝ) ≤ w223642 := Int.floor_le w223642
  have hmem : ∀ x α, w877402 𝓔 N x α ∈ Finset.Icc (-F) F := by
    intro x α
    have h := hR x α
    rw [abs_le] at h
    rw [Finset.mem_Icc]
    constructor
    · have h' : ((-w877402 𝓔 N x α : ℤ) : ℝ) ≤ w223642 := by push_cast; linarith
      have := Int.le_floor.mpr h'
      linarith
    · exact Int.le_floor.mpr h.2
  let f : w799124 𝓔 N → (w536022 κ m → ↥(Finset.Icc (-F) F)) := fun x α => ⟨w877402 𝓔 N x α, hmem x α⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply hinj
    funext α
    have := congrArg Subtype.val (congrFun hxy α)
    simpa [f] using this
  have hc1 := Fintype.card_le_of_injective f hf
  have w581741 : (((Finset.Icc (-F) F).card : ℕ) : ℤ) = 2 * F + 1 := by
    rw [Int.card_Icc, Int.toNat_of_nonneg (by linarith)]
    ring
  have w009678 : Fintype.card (w536022 κ m → ↥(Finset.Icc (-F) F)) = (Finset.Icc (-F) F).card ^ (κ * (m + 1)) := by
    rw [Fintype.card_fun, Fintype.card_coe]
    simp [w536022, Fintype.card_prod, Fintype.card_fin]
  have w170582 : (((Finset.Icc (-F) F).card : ℕ) : ℝ) = 2 * (F : ℝ) + 1 := by
    exact_mod_cast w581741
  have w559366 : (Fintype.card (w799124 𝓔 N) : ℝ) ≤ (3 * w223642) ^ (κ * (m + 1)) := by
    have h1 : (Fintype.card (w799124 𝓔 N) : ℝ) ≤ (((Finset.Icc (-F) F).card : ℕ) : ℝ) ^ (κ * (m + 1)) := by
      exact_mod_cast hc1.trans (le_of_eq w009678)
    refine h1.trans ?_
    rw [w170582]
    apply pow_le_pow_left₀ (by positivity)
    linarith
  have hpos : (0 : ℝ) < 3 * w223642 := by linarith
  have w823810 : 0 ≤ Real.log (3 * w223642) := Real.log_nonneg (by linarith)
  rcases Nat.eq_zero_or_pos (Fintype.card (w799124 𝓔 N)) with h0 | h0
  · rw [h0]
    simp only [Nat.cast_zero, Real.log_zero]
    positivity
  · have := Real.log_le_log (by exact_mod_cast h0) w559366
    rw [Real.log_pow] at this
    push_cast at this
    linarith

end w920300.Filter.w331165
