module
public import P.M95130
public import P.M77053

@[expose] public section

noncomputable section

namespace w387988

open NumberField IsDedekindDomain Real Module Polynomial w351061

private theorem w398625 (F : Type) [Field F] [NumberField F] (hP : w715564) :
    w647290 (-1 : F) ≤ log 2 := by
  have w181343 : ∀ v : HeightOneSpectrum (𝓞 F),
      (v.valuation F (-1 : F) ≠ 1 ∨ v.valuation F ((-1 : F) - 1) ≠ 1) ↔ ((2 : ℕ) : 𝓞 F) ∈ v.asIdeal := by
    intro v
    have h1 : v.valuation F (-1 : F) = 1 := by simp
    have h2 : v.valuation F ((-1 : F) - 1) = v.valuation F (((2 : ℕ) : 𝓞 F) : F) := by
      rw [show (-1 : F) - 1 = -(((2 : ℕ) : 𝓞 F) : F) by simp; norm_num; rfl, Valuation.map_neg]
    rw [h2, h1]
    have hle := HeightOneSpectrum.valuation_le_one (K := F) v ((2 : ℕ) : 𝓞 F)
    rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := F)]
    constructor
    · rintro (h | h)
      · exact absurd rfl h
      · exact lt_of_le_of_ne hle h
    · exact fun h => Or.inr h.ne
  have h := hP F 2 two_ne_zero
  simp only [Nat.cast_ofNat] at h ⊢
  unfold w647290
  convert h using 2
  refine finsum_congr fun v => ?_
  have := w181343 v
  simp only [Nat.cast_ofNat] at this
  rw [propext this]

theorem w291459 : w730685 := by
  intro F _ _ δ B hδ w548096
  have w183632 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hne1 : (-1 : F) ≠ 1 := by
    intro h
    have h2 : ((2 : ℕ) : F) = 0 := by push_cast; linear_combination -h
    exact two_ne_zero (Nat.cast_eq_zero.mp h2)
  have hh := w548096 (-1) w183632 hne1
  have w774704 : ht (-1 : F) = 0 := by
    simp [ht, Height.logHeight₁_neg, Height.logHeight₁_one]
  have hn := w398625 F w442970
  rw [w774704] at hh
  have hpos : (0 : ℝ) < 1 + δ := by linarith
  have : 0 ≤ w647290 (-1 : F) + B := nonneg_of_mul_nonneg_right hh hpos
  linarith

end w387988
