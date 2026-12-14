module
public import P.M15720

noncomputable section
namespace w439130.w611278.w561494.v722125
open Dual IntermediateField Filter
open scoped NNReal

public theorem w176128 : w136044 := by
  intro Φ Ψ _ _ _ _ W w l l' S hl hl' hS hy
  have w161593 : ∀ n y, W (l n y) = w y := fun n y => DFunLike.congr_fun (hl n) y
  have w976299 : ∀ n y, W (l' n y) = w y := fun n y => DFunLike.congr_fun (hl' n) y
  have w375114 : ∀ ε t A : ℝ≥0, A ≠ 0 → t ≤ A → ε / A * t ≤ ε := fun ε t A hA h =>
    (mul_le_mul_of_nonneg_left h zero_le).trans (div_mul_cancel₀ ε hA).le
  let K : IntermediateField w687479 Φ :=
    { carrier := {y | ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ n in atTop, W (l' n y - l n y) ≤ ε}
      zero_mem' := fun ε _ => Eventually.of_forall fun n => by simp
      one_mem' := fun ε _ => Eventually.of_forall fun n => by simp
      algebraMap_mem' := fun r ε _ => Eventually.of_forall fun n => by simp [AlgHom.commutes]
      add_mem' := by
        intro x y hx hy ε hε
        filter_upwards [hx ε hε, hy ε hε] with n h1 h2
        have e : l' n (x + y) - l n (x + y) = (l' n x - l n x) + (l' n y - l n y) := by
          rw [map_add, map_add]; ring
        rw [e]
        exact W.map_add_le h1 h2
      mul_mem' := by
        intro x y hx hy ε hε
        have hA : w x + w y + 1 ≠ 0 := by positivity
        have hε' : 0 < ε / (w x + w y + 1) := div_pos hε (by positivity)
        filter_upwards [hx _ hε', hy _ hε'] with n h1 h2
        have e : l' n (x * y) - l n (x * y) = l' n x * (l' n y - l n y) + (l' n x - l n x) * l n y := by
          rw [map_mul, map_mul]; ring
        rw [e]
        refine W.map_add_le ?_ ?_
        · rw [map_mul, w976299]
          calc w x * W (l' n y - l n y) ≤ w x * (ε / (w x + w y + 1)) := mul_le_mul_of_nonneg_left h2 zero_le
            _ = ε / (w x + w y + 1) * w x := mul_comm _ _
            _ ≤ ε := w375114 _ _ _ hA (le_add_right (le_add_right le_rfl))
        · rw [map_mul, w161593]
          calc W (l' n x - l n x) * w y ≤ ε / (w x + w y + 1) * w y := mul_le_mul_of_nonneg_right h1 zero_le
            _ ≤ ε := w375114 _ _ _ hA (le_add_right (le_add_left le_rfl))
      inv_mem' := by
        intro x hx ε hε
        rcases eq_or_ne x 0 with rfl | hx0
        · exact Eventually.of_forall fun n => by simp
        have hw : w x ≠ 0 := w161593 0 x ▸ (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hx0)
        filter_upwards [hx (ε * (w x * w x)) (by positivity)] with n h
        have h1 : l' n x ≠ 0 := (map_ne_zero _).2 hx0
        have h2 : l n x ≠ 0 := (map_ne_zero _).2 hx0
        have e : l' n x⁻¹ - l n x⁻¹ = (l' n x)⁻¹ * (l n x - l' n x) * (l n x)⁻¹ := by
          rw [map_inv₀, map_inv₀, mul_sub, sub_mul, inv_mul_cancel₀ h1, one_mul, mul_assoc, mul_inv_cancel₀ h2,
            mul_one]
        rw [e, map_mul, map_mul, map_inv₀, map_inv₀, w976299, w161593, Valuation.map_sub_swap]
        calc (w x)⁻¹ * W (l' n x - l n x) * (w x)⁻¹ ≤ (w x)⁻¹ * (ε * (w x * w x)) * (w x)⁻¹ := by gcongr
          _ = ε := by field_simp }
  have hle : adjoin w687479 S ≤ K := adjoin_le_iff.2 fun y h => hy y h
  rw [hS] at hle
  exact fun y => hle (mem_top (x := y))

end w439130.w611278.w561494.v722125
