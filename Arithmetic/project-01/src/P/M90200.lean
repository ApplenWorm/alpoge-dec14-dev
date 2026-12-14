import P.M94968
import P.M53652
set_option autoImplicit false

namespace w675311.w776185
open Matrix hiding vec
open scoped InnerProductSpace
open w341306 w341306.w776185

theorem w836464 : w580170 → w211864 → w839393 := by
  intro pl w161593 n r p N T Y w779923 hN wt on sp
  obtain ⟨w723868, v⟩ := w161593 r
  have w131407 : ∀ X : Matrix (Fin r) (Fin r) ℂ, ‖v821038 X‖ ^ 2 = (trace (Xᴴ * X)).re := fun X => by
    rw [← (v X X).1]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) (v821038 X)).symm
  obtain ⟨-, p2, w042049, -⟩ := pl (Matrix (Fin r) (Fin r) ℂ) n N
  obtain ⟨w087246, -, w105579, w358612, -⟩ := w042049 w779923
  have he : ∀ k, (v780494 n k N)ᴴ = v780494 n k N := (p2 (fun x x' => xᴴ = x') N conjTranspose_one hN (by
    rintro x _ y _ rfl rfl
    exact ⟨conjTranspose_add x y, conjTranspose_mul x y⟩) (by
    rintro c x _ rfl
    exact (conjTranspose_smul (c : ℂ) x).trans (congrArg (· • xᴴ) (Complex.conj_ofReal c)))).1
  have w747348 : ‖v821038 N‖ ^ 2 ≤ (n : ℝ) ^ 2 * r := by
    rw [w131407, hN]
    refine v458626.w876548 (P := fun k => v780494 n k N) w105579 w358612 fun k => (sq_nonneg ‖v821038 (v780494 n k N)‖).trans_eq ?_
    rw [w131407, he, w087246, if_pos rfl]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 sp
  have e : ∑ a, c a • Y a = T := w723868.1 (by simpa only [map_sum, map_smul] using hc)
  have e2 : v821038 (Tᴴ * T - T * Tᴴ) = ∑ a, c a • v821038 (Tᴴ * Y a - Y a * Tᴴ) := by
    have h := v458626.w067924 Tᴴ c Y
    rw [e] at h
    rw [h, map_sum]
    exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
  have w583709 := v458626.v015092 on (fun a => v821038 (Tᴴ * Y a - Y a * Tᴴ)) c
  rw [hc, ← e2] at w583709
  have w462446 : 2 * ‖v821038 T‖ ^ 2 ≤ ‖v821038 N‖ * ‖v821038 (Tᴴ * T - T * Tᴴ)‖ := by
    refine le_trans (le_of_eq ?_) (re_inner_le_norm (𝕜 := ℂ) _ _)
    rw [(v _ _).1, hN, v458626.w033404 wt, w131407]
    simp
  exact v458626.v952775 (sq_nonneg _) (Finset.sum_nonneg fun a _ => sq_nonneg _) w462446 w747348 w583709

end w675311.w776185
