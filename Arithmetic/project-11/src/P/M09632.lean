import P.M47634

section

noncomputable section
open NumberField Module w702762

namespace w403962.w179356.w915357.v761457
open w439130 w439130.v262029 w439130.v262029.w451509 w439130.v262029.w451509.v502029

theorem w662437 (dvd : w290609.v555161.w546240) (K : Type) [Field K]
    [NumberField K] (m : ℕ)
    (hm : 0 < m)
    (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) :
    (discr K).natAbs ≤ m ^ (finrank ℚ K ^ 2 + 1) := by
  have hd : (discr K).natAbs ∣ m ^ finrank ℚ K ^ 2 := by
    have := Int.natAbs_dvd_natAbs.mpr (dvd K m hm h)
    simpa [Int.natAbs_pow] using this
  calc (discr K).natAbs ≤ m ^ finrank ℚ K ^ 2 := Nat.le_of_dvd (pow_pos hm _) hd
    _ ≤ m ^ (finrank ℚ K ^ 2 + 1) := Nat.pow_le_pow_right hm (Nat.le_succ _)

theorem w096217 (n g : ℕ) :
    (((n + 1) * (g + 1) - 1 : ℕ) : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) * ((g : ℝ) + 1) := by
  have h : 1 ≤ (n + 1) * (g + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [Nat.cast_sub h]
  push_cast
  ring

theorem w360431 (m n g : ℕ) :
    ((m ^ (n + 1) : ℕ) : ℝ) ^ (1 / (((n + 1) * (g + 1) - 1 : ℕ) + 1 : ℝ)) =
        (m : ℝ) ^ (1 / (g + 1 : ℝ)) := by
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hg : (g : ℝ) + 1 ≠ 0 := by positivity
  rw [w096217, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]
  congr 1
  field_simp

end w403962.w179356.w915357.v761457

namespace w403962.w179356.w915357
open w439130 w439130.v262029 w439130.v262029.w451509 w439130.v262029.w451509.v502029

theorem w652100 : w311059 := by
  intro C dvd core d g m hm
  have hmM : m ≤ m ^ (d ^ 2 + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) m
  obtain ⟨hfin, hcard⟩ := core d ((d ^ 2 + 1) * (g + 1) - 1) m (m ^ (d ^ 2 + 1)) hm hmM
  have hsub : {K : w061165 | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m} ⊆
      {K : w061165 | finrank ℚ K.1 = d ∧ (discr K.1).natAbs ≤ m ^ (d ^ 2 + 1) ∧
        ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m} := by
    rintro K ⟨hK, hp⟩
    refine ⟨hK, ?_, hp⟩
    have := v761457.w662437 dvd K.1 m hm hp
    rwa [hK] at this
  refine ⟨hfin.subset hsub, ?_⟩
  calc (Set.ncard _ : ℝ) ≤ _ := by exact_mod_cast Set.ncard_le_ncard hsub hfin
    _ ≤ C d ((d ^ 2 + 1) * (g + 1) - 1) *
        ((m ^ (d ^ 2 + 1) : ℕ) : ℝ) ^ (1 / (((d ^ 2 + 1) * (g + 1) - 1 : ℕ) + 1 : ℝ)) := hcard
    _ = w981089 C d g * (m :        ℝ) ^ (1 / (g + 1 : ℝ)) := by
      rw [v761457.w360431];         rfl

end w403962.w179356.w915357
