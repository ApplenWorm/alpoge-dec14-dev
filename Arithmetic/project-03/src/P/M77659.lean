import P.M78616
import P.M64288
import P.M03288

namespace w595962

open w242173.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ}

theorem v155653.w499241 (s : v155653 Ω W) (h : w421579 Ω) : w421579 W := by
  cases s with
  | translate S hS => exact w368538 h hS
  | rotate U hU => exact w974912 h hU
  | invert i => exact w711506 h i

theorem w921213 (h : w421579 Ω) (S : Matrix ν ν ℤ) (hS : S.IsSymm) (c : V ν) :
    ∃ a, ‖w385834 (Ω + S.map (↑)) c‖ = ‖w385834 Ω a‖ := by
  obtain ⟨T, hT⟩ := w866868 hS
  obtain ⟨a, ha⟩ := (hT Ω h).w777856 c
  exact ⟨a, by simp [ha]⟩

theorem w683743 (h : w421579 Ω) (U : Matrix ν ν ℤ) (hU : IsUnit U.det) (c : V ν) :
    ∃ a, ‖w385834 ((U.map (↑))ᵀ * Ω * U.map (↑)) c‖ = ‖w385834 Ω a‖ := by
  obtain ⟨T, hT⟩ := w756514 hU
  obtain ⟨a, ha⟩ := (hT Ω h).w777856 c
  exact ⟨a, by simp [ha]⟩

theorem w385081 (h : w421579 Ω) (i : ν) (c : V ν) :
    ∃ a, ‖w385834 (w452761 i Ω) c‖ ^ 2 = ‖Ω i i‖ * ‖w385834 Ω a‖ ^ 2 := by
  obtain ⟨a, ha⟩ := (w432085 h i).w777856 c
  have h0 : Ω i i ≠ 0 := fun e => by simpa [e] using w198538 h i
  have h1 : ‖(-I * Ω i i) ^ (1 / 2 : ℂ)‖ ^ 2 = ‖Ω i i‖ := by
    rw [← norm_pow, one_div, cpow_ofNat_inv_pow]
    simp
  refine ⟨a, ?_⟩
  rw [ha, mul_pow, norm_div, div_pow, h1, norm_one, one_pow, ← mul_assoc, mul_one_div_cancel (norm_ne_zero_iff.2 h0),
    one_mul]

end w595962
