module
public import P.M56585

@[expose] public section

noncomputable section

open w563048.V IntermediateField
open scoped WithZero

namespace w655421

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [w523590 k F]

theorem w301084 {x : F} (hx : w903725 k x) : v410370 (w963748 k x) := by
  obtain ⟨ω, hω, -⟩ := w823919 hx
  exact hω.v599583

theorem w408814 {x : F} (hx : w903725 k x) :
    (w963748 k x).degree = 2 * (w236986 k F : ℤ) - 2 ∧ v750528 (w963748 k x) = w236986 k F :=
  (w301084 hx).v957260

theorem w931112 {x : F} (hx : w903725 k x) {n : ℕ} (hn : 2 ≤ n) (hg : 2 ≤ w236986 k F) :
    (Module.finrank k (w943667 k x n) : ℤ) = (2 * n - 1) * ((w236986 k F : ℤ) - 1) := by
  obtain ⟨w795580, -⟩ := w408814 hx
  have w227885 := w301084 hx ((n : ℤ) • w963748 k x)
  have hsub : w963748 k x - (n : ℤ) • w963748 k x = (1 - (n : ℤ)) • w963748 k x := by
    rw [sub_smul, one_smul]
  have hneg : (w963748 k x - (n : ℤ) • w963748 k x).degree < 0 := by
    rw [hsub, map_zsmul, w795580, smul_eq_mul]
    have h1 : (1 : ℤ) - n < 0 := by omega
    have h2 : (0 : ℤ) < 2 * (w236986 k F : ℤ) - 2 := by omega
    nlinarith
  have w579418 : v750528 (w963748 k x - (n : ℤ) • w963748 k x) = 0 := by
    rw [v750528, w947708 hneg, finrank_bot]
  rw [w579418, map_zsmul, w795580, smul_eq_mul] at w227885
  change (v750528 ((n : ℤ) • w963748 k x) : ℤ) = _
  push_cast at w227885
  linear_combination w227885

end w655421
