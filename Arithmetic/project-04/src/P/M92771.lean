import Mathlib
import P.M62824
import P.M13907
import P.M54329
import P.M30804

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace w733392.C.w575666

open Polynomial WeierstrassCurve.Affine

noncomputable section

variable {w131897 : Type} [Field w131897] [DecidableEq w131897]
variable {Γ₀ : Type} [LinearOrderedCommGroupWithZero Γ₀]

theorem w336481 (v : Valuation w131897 Γ₀) (n : ℕ) : v (n : w131897) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ]; exact v.map_add_le ih (le_of_eq v.map_one)

theorem w689556 (v : Valuation w131897 Γ₀) (e w r : w131897) (η : Γ₀) (hη : η < 1) (he : v e ≤ η)
    (hw : v w ≤ η) (hr : v r ≤ 1) : v (w260479 e w r - 2 * (1 + r)) ≤ η := by
  have w749172 : v (e * r) ≤ η := by
    rw [v.map_mul]
    calc v e * v r ≤ η * 1 := mul_le_mul' he hr
      _ = η := mul_one η
  have w270717 : v (e * r) < 1 := lt_of_le_of_lt w749172 hη
  have h1 : v (1 - e * r) = 1 := v.map_one_sub_of_lt w270717
  have w713276 : 1 - e * r ≠ 0 := by
    intro h; rw [h, v.map_zero] at h1; exact zero_ne_one h1
  have eq : w260479 e w r - 2 * (1 + r) =
      (2 * (1 + r) * (3 * (e * r) - (e * r) ^ 2) + 4 * w * r) / (1 - e * r) ^ 2 := by
    unfold w260479; field_simp; ring
  rw [eq, map_div₀, map_pow, h1, one_pow, div_one]
  have h1r : v (1 + r) ≤ 1 := v.map_add_le (le_of_eq v.map_one) hr
  have h2 : v (2 : w131897) ≤ 1 := by exact_mod_cast w336481 v 2
  have h3 : v (3 : w131897) ≤ 1 := by exact_mod_cast w336481 v 3
  have h4 : v (4 : w131897) ≤ 1 := by exact_mod_cast w336481 v 4
  have hq : v (3 * (e * r) - (e * r) ^ 2) ≤ η := by
    apply v.map_sub_le
    · rw [v.map_mul]
      calc v 3 * v (e * r) ≤ 1 * η := mul_le_mul' h3 w749172
        _ = η := one_mul η
    · rw [map_pow, sq]
      calc v (e * r) * v (e * r) ≤ 1 * η := mul_le_mul' w270717.le w749172
        _ = η := one_mul η
  apply v.map_add_le
  · rw [v.map_mul, v.map_mul]
    calc v 2 * v (1 + r) * v (3 * (e * r) - (e * r) ^ 2) ≤ 1 * 1 * η :=
          mul_le_mul' (mul_le_mul' h2 h1r) hq
      _ = η := by rw [one_mul, one_mul]
  · rw [v.map_mul, v.map_mul]
    calc v 4 * v w * v r ≤ 1 * η * 1 := mul_le_mul' (mul_le_mul' h4 hw) hr
      _ = η := by rw [one_mul, mul_one]

theorem w601871 [CharZero w131897] (v : Valuation w131897 Γ₀) (l : w131897) (hl : l ≠ 0) (w239942 : l ≠ 1)
    (T : (w651222 l).toAffine.Point) (hT : T ≠ 0) (w254762 : w972207 T ≠ 0) (η : Γ₀) (hη : η < 1)
    (he : v (l * (w972207 T)⁻¹ ^ 2) ≤ η) (hw : v (v150566 l * (w972207 T)⁻¹) ≤ η) (i : ℕ) :
    (v (w687699 T i - (i : w131897) ^ 2) ≤ η ∧ (i • T ≠ 0 → w972207 (i • T) ≠ 0)) ∧
      (v (w687699 T (i + 1) - ((i + 1 : ℕ) : w131897) ^ 2) ≤ η ∧
        ((i + 1) • T ≠ 0 → w972207 ((i + 1) • T) ≠ 0)) := by
  have h2 : v (2 : w131897) ≤ 1 := by exact_mod_cast w336481 v 2
  induction i with
  | zero =>
    refine ⟨⟨?_, fun h => absurd (zero_nsmul T) h⟩, ⟨?_, fun _ => by simpa using w254762⟩⟩
    · rw [w973001]; simp
    · rw [zero_add, w567117 T w254762]; simp
  | succ k ih =>
    obtain ⟨⟨hk, -⟩, ⟨w578897, w676633⟩⟩ := ih
    refine ⟨⟨w578897, w676633⟩, ?_⟩
    have hr1 : v (w687699 T (k + 1)) ≤ 1 := by
      have : w687699 T (k + 1) = (w687699 T (k + 1) - ((k + 1 : ℕ) : w131897) ^ 2) + ((k + 1 : ℕ) : w131897) ^ 2 := by
        ring
      rw [this]
      exact v.map_add_le (w578897.trans hη.le) (by rw [map_pow]; exact pow_le_one' (w336481 v _) 2)
    have w713276 : w972207 ((k + 1) • T) * w972207 T ≠ l := by
      intro h
      by_cases hx : w972207 ((k + 1) • T) = 0
      · rw [hx, zero_mul] at h; exact hl h.symm
      · have h1 : l * (w972207 T)⁻¹ ^ 2 * w687699 T (k + 1) = 1 := by
          unfold w687699
          have e : l * (w972207 T)⁻¹ ^ 2 * (w972207 T * (w972207 ((k + 1) • T))⁻¹) =
              l / (w972207 ((k + 1) • T) * w972207 T) := by
            field_simp
            try ring
          rw [e, div_eq_one_iff_eq (mul_ne_zero hx w254762)]
          exact h.symm
        have hlt : v (l * (w972207 T)⁻¹ ^ 2 * w687699 T (k + 1)) < 1 := by
          rw [v.map_mul]
          calc _ ≤ η * 1 := mul_le_mul' he hr1
            _ < 1 := by rwa [mul_one]
        rw [h1, v.map_one] at hlt
        exact lt_irrefl _ hlt
    obtain ⟨nz, hrec⟩ := w401840 l hl w239942 ((k + 1) • T) T hT w254762 w676633 w713276
    have e2 : (k + 1 + 1) • T = (k + 1) • T + T := succ_nsmul T (k + 1)
    have w235375 : k • T = (k + 1) • T - T := by rw [succ_nsmul, add_sub_cancel_right]
    have w078054 : w687699 T (k + 1 + 1) + w687699 T k =
        w260479 (l * (w972207 T)⁻¹ ^ 2) (v150566 l * (w972207 T)⁻¹) (w687699 T (k + 1)) := by
      unfold w687699; rw [e2, w235375]; exact hrec
    refine ⟨?_, by rw [e2]; exact nz⟩
    have hE := w689556 v _ _ _ η hη he hw hr1
    have key : w687699 T (k + 1 + 1) - ((k + 1 + 1 : ℕ) : w131897) ^ 2 =
        (w260479 (l * (w972207 T)⁻¹ ^ 2) (v150566 l * (w972207 T)⁻¹) (w687699 T (k + 1)) - 2 * (1 + w687699 T (k + 1))) +
          (2 * (w687699 T (k + 1) - ((k + 1 : ℕ) : w131897) ^ 2) - (w687699 T k - (k : w131897) ^ 2)) := by
      rw [← w078054]; push_cast; ring
    rw [key]
    apply v.map_add_le hE
    apply v.map_sub_le _ hk
    rw [v.map_mul]
    calc v 2 * _ ≤ 1 * η := mul_le_mul' h2 w578897
      _ = η := one_mul η

end

end w733392.C.w575666

namespace w733392.C

open WeierstrassCurve.Affine

theorem w215429 : w559187 := by
  intro w131897 _ _ _ Γ₀ _ v l hl w239942 T n hn w517172 hT
  by_cases w254762 : w972207 T = 0
  · rw [w254762, v.map_zero, zero_mul]; exact zero_le'
  have hvx : v (w972207 T) ≠ 0 := (Valuation.ne_zero_iff v).mpr w254762
  have hinv : v (w972207 T)⁻¹ = (v (w972207 T))⁻¹ := map_inv₀ v _
  have hm1 : (1 : Γ₀) ≤ max 1 (v l) := le_max_left _ _
  by_cases hη : max 1 (v l) * v (w972207 T)⁻¹ < 1
  · have hu : v (w972207 T)⁻¹ ≤ max 1 (v l) * v (w972207 T)⁻¹ := le_mul_of_one_le_left' hm1
    have hu1 : v (w972207 T)⁻¹ ≤ 1 := hu.trans hη.le
    have he : v (l * (w972207 T)⁻¹ ^ 2) ≤ max 1 (v l) * v (w972207 T)⁻¹ := by
      rw [v.map_mul, map_pow, sq, ← mul_assoc]
      calc v l * v (w972207 T)⁻¹ * v (w972207 T)⁻¹ ≤ max 1 (v l) * v (w972207 T)⁻¹ * 1 :=
            mul_le_mul' (mul_le_mul' (le_max_right _ _) le_rfl) hu1
        _ = _ := mul_one _
    have hw : v (v150566 l * (w972207 T)⁻¹) ≤ max 1 (v l) * v (w972207 T)⁻¹ := by
      rw [v.map_mul]
      apply mul_le_mul' _ le_rfl
      rw [v150566, v.map_neg]
      exact v.map_add _ _ |>.trans (by rw [v.map_one])
    obtain ⟨⟨h, -⟩, -⟩ := w575666.w601871 v l hl w239942 T hT w254762 _ hη he hw n
    rw [w575666.w795128 T n w517172, zero_sub, v.map_neg, map_pow] at h
    calc v (w972207 T) * v (n : w131897) ^ 2 ≤ v (w972207 T) * (max 1 (v l) * v (w972207 T)⁻¹) := mul_le_mul' le_rfl h
      _ = max 1 (v l) := by rw [hinv, mul_comm (max 1 (v l)), ← mul_assoc, mul_inv_cancel₀ hvx, one_mul]
  · push Not at hη
    have hx : v (w972207 T) ≤ max 1 (v l) := by
      calc v (w972207 T) = v (w972207 T) * 1 := (mul_one _).symm
        _ ≤ v (w972207 T) * (max 1 (v l) * v (w972207 T)⁻¹) := mul_le_mul' le_rfl hη
        _ = max 1 (v l) := by rw [hinv, mul_comm (max 1 (v l)), ← mul_assoc, mul_inv_cancel₀ hvx, one_mul]
    calc v (w972207 T) * v (n : w131897) ^ 2 ≤ max 1 (v l) * 1 :=
          mul_le_mul' hx (pow_le_one' (w575666.w336481 v n) 2)
      _ = max 1 (v l) := mul_one _

end w733392.C
