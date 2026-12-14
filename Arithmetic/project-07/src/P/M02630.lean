module

public import P.M05358

@[expose] public section

noncomputable section
namespace w439130.w979832.w952568
open MvPolynomial

namespace w940712

theorem w436850 {X : ℝ} (hX : 1 ≤ X) (N g : ℕ) :
    (X ^ N) ^ (1 / ((2 * (g + 1) * N : ℕ) + 1 : ℝ)) ≤ X ^ (1 / (2 * (g + 1)) : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  apply Real.rpow_le_rpow_of_exponent_le hX
  have hg : (0 : ℝ) < 2 * ((g : ℝ) + 1) := by positivity
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  push_cast
  rw [mul_one_div, div_le_div_iff₀ (by positivity) hg]
  nlinarith

theorem w416797 {X : ℝ} (hX : 1 ≤ X) (g : ℕ) :
    X ^ (1 / (2 * (g + 1)) : ℝ) * X ^ (1 / (2 * (g + 1)) : ℝ) = X ^ (1 / (g + 1) : ℝ) := by
  rw [← Real.rpow_add (by linarith)]
  congr 1
  have hg : (0 : ℝ) < (g : ℝ) + 1 := by positivity
  field_simp
  ring

end w940712

open w940712 in
theorem w145316 : w940712 := by
  intro K₀ m N g X S hK hX ⟨D, q, H, φ, hDN, hq, hcoeff, hnot, h0, hH, hS, w423081⟩
  have w613879 : 1 ≤ X ^ N := one_le_pow₀ hX
  have w547519 : D ≤ 2 * (g + 1) * N := hDN.trans (Nat.le_mul_of_pos_left N (by omega))
  have ha : 0 ≤ X ^ (1 / (2 * (g + 1)) : ℝ) := Real.rpow_nonneg (by linarith) _
  have w555879 : (S.card : ℝ) ≤ N * (S.image φ).card := by
    have : S.card ≤ N * (S.image φ).card := by
      rw [Finset.card_eq_sum_card_image φ S]
      calc ∑ w ∈ S.image φ, (S.filter fun x => φ x = w).card ≤ ∑ _w ∈ S.image φ, N :=
            Finset.sum_le_sum fun w _ => w423081 w
        _ = N * (S.image φ).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    exact_mod_cast this
  have hT : ∀ h ∈ H, (((S.image φ).filter fun w => eval w q = h).card : ℝ) ≤
      K₀ (2 * (g + 1) * N) * X ^ (1 / (2 * (g + 1)) : ℝ) := by
    intro h hh
    refine (hK (2 * (g + 1) * N) D w547519 (X ^ N) w613879 q h _ hq (by rintro rfl; exact h0 hh) hcoeff hnot ?_).trans
      (mul_le_mul_of_nonneg_left (w436850 hX N g) (Nat.cast_nonneg _))
    intro z hz
    obtain ⟨w922698, hz2⟩ := Finset.mem_filter.1 hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 w922698
    exact ⟨(hS x hx).1, hz2⟩
  have w102701 : S.image φ ⊆ H.biUnion fun h => (S.image φ).filter fun w => eval w q = h := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hw
    exact Finset.mem_biUnion.2 ⟨_, (hS x hx).2, Finset.mem_filter.2 ⟨hw, rfl⟩⟩
  have himage : ((S.image φ).card : ℝ) ≤ H.card * (K₀ (2 * (g + 1) * N) * X ^ (1 / (2 * (g + 1)) : ℝ)) := by
    calc ((S.image φ).card : ℝ)
        ≤ ∑ h ∈ H, (((S.image φ).filter fun w => eval w q = h).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card w102701).trans Finset.card_biUnion_le
      _ ≤ ∑ _h ∈ H, K₀ (2 * (g + 1) * N) * X ^ (1 / (2 * (g + 1)) : ℝ) := Finset.sum_le_sum hT
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have w930635 : 0 ≤ (K₀ (2 * (g + 1) * N) : ℝ) * X ^ (1 / (2 * (g + 1)) : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) ha
  calc (S.card : ℝ) ≤ N * (S.image φ).card := w555879
    _ ≤ N * (H.card * (K₀ (2 * (g + 1) * N) * X ^ (1 / (2 * (g + 1)) : ℝ))) :=
        mul_le_mul_of_nonneg_left himage (Nat.cast_nonneg N)
    _ ≤ N * ((N * X ^ (1 / (2 * (g + 1)) : ℝ)) * (K₀ (2 * (g + 1) * N) * X ^ (1 / (2 * (g + 1)) : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hH w930635) (Nat.cast_nonneg N)
    _ = N * (N * K₀ (2 * (g + 1) * N)) * (X ^ (1 / (2 * (g + 1)) : ℝ) * X ^ (1 / (2 * (g + 1)) : ℝ)) := by ring
    _ = N * (N * K₀ (2 * (g + 1) * N)) * X ^ (1 / (g + 1) : ℝ) := by rw [w416797 hX g]

end w439130.w979832.w952568
