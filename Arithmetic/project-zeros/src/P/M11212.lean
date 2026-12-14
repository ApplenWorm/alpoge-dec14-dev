module
public import P.M68843

@[expose] public section

noncomputable section

namespace w920300.Base.w652680.w806103

open w920300.Filter

theorem w328533 {κ m N : ℕ} [NeZero N] (𝓔 : Finset (w536022 κ m → ℤ)) (w713276 : 𝓔.Nonempty)
    (hinj : Function.Injective (w877402 𝓔 N)) {B : ℝ} (hB : 0 ≤ B) (w700477 : ∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ B) :
    Real.log 𝓔.card + (Fintype.card (w536022 κ m) : ℝ) * Real.log N
      ≤ (Fintype.card (w536022 κ m) : ℝ) * Real.log (2 * B + 1) := by
  have w428092 : ∀ x : w799124 𝓔 N, w877402 𝓔 N x ∈ Fintype.piFinset (fun _ : w536022 κ m => Finset.Icc (-⌊B⌋) ⌊B⌋) := by
    intro x
    rw [Fintype.mem_piFinset]
    intro α
    rw [Finset.mem_Icc]
    have h1 := abs_le.mp (w700477 x α)
    constructor
    · rw [neg_le]
      exact Int.le_floor.mpr (by push_cast; linarith [h1.1])
    · exact Int.le_floor.mpr h1.2
  have hcard : Fintype.card (w799124 𝓔 N)
      ≤ (Fintype.piFinset fun _ : w536022 κ m => Finset.Icc (-⌊B⌋) ⌊B⌋).card := by
    rw [← Finset.card_univ]
    exact Finset.card_le_card_of_injOn (w877402 𝓔 N) (by intro x _; exact w428092 x)
      (by intro a _ b _ hab; exact hinj hab)
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc] at hcard
  have w064394 : Fintype.card (w799124 𝓔 N) = 𝓔.card * N ^ Fintype.card (w536022 κ m) := by
    simp [w799124, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, ZMod.card]
  rw [w064394] at hcard
  have w646646 : 0 ≤ ⌊B⌋ := Int.floor_nonneg.mpr hB
  have hM : (((⌊B⌋ + 1 - -⌊B⌋).toNat : ℕ) : ℝ) ≤ 2 * B + 1 := by
    have e : (((⌊B⌋ + 1 - -⌊B⌋).toNat : ℕ) : ℤ) = ⌊B⌋ + 1 - -⌊B⌋ := Int.toNat_of_nonneg (by omega)
    have e' : (((⌊B⌋ + 1 - -⌊B⌋).toNat : ℕ) : ℝ) = ((⌊B⌋ + 1 - -⌊B⌋ : ℤ) : ℝ) := by exact_mod_cast e
    rw [e']
    push_cast
    linarith [Int.floor_le B]
  have w559366 : (𝓔.card : ℝ) * (N : ℝ) ^ Fintype.card (w536022 κ m) ≤ (2 * B + 1) ^ Fintype.card (w536022 κ m) := by
    calc (𝓔.card : ℝ) * (N : ℝ) ^ Fintype.card (w536022 κ m)
        = ((𝓔.card * N ^ Fintype.card (w536022 κ m) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (((⌊B⌋ + 1 - -⌊B⌋).toNat ^ Fintype.card (w536022 κ m) : ℕ) : ℝ) := by exact_mod_cast hcard
      _ = (((⌊B⌋ + 1 - -⌊B⌋).toNat : ℕ) : ℝ) ^ Fintype.card (w536022 κ m) := by push_cast; ring
      _ ≤ (2 * B + 1) ^ Fintype.card (w536022 κ m) := pow_le_pow_left₀ (by positivity) hM _
  have hE : (0 : ℝ) < 𝓔.card := by exact_mod_cast w713276.card_pos
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have := Real.log_le_log (by positivity) w559366
  rw [Real.log_mul hE.ne' (by positivity), Real.log_pow, Real.log_pow] at this
  exact this

end w920300.Base.w652680.w806103
