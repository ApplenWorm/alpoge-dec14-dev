import P.M41859
import Mathlib.Data.Set.Card.Arithmetic

section

noncomputable section
namespace w403962.w290609.v555161.w935498
open w702762 NumberField Module

def w759890 (d D : ℕ) : Set w061165 := {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D}

def w868730 (d m : ℕ) : Set w061165 :=
  {K | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}

theorem w087104 (d D : ℕ) : w759890 d D ⊆ w868730 d D := by
  rintro K ⟨hd, hD⟩
  exact ⟨hd, fun p _ hp => hD ▸ Int.natCast_dvd.1 hp⟩

theorem w364068 (d : ℕ) (X : ℝ) :
    {K : w061165 | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X} ⊆ ⋃ D ∈ Finset.Icc 1 ⌊X⌋₊,
        w759890 d D := by
  rintro K ⟨hd, hX⟩
  have h0 : (discr K.1).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (discr_ne_zero K.1)
  have hcast : ((discr K.1).natAbs : ℝ) = |(discr K.1 : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  simp only [Set.mem_iUnion, Finset.mem_Icc]
  exact ⟨_, ⟨Nat.one_le_iff_ne_zero.2 h0, Nat.le_floor (hcast ▸ hX)⟩, hd, rfl⟩

end w403962.w290609.v555161.w935498
