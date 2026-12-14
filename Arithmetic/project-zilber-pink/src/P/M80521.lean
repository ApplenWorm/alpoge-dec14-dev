import P.M68241
import P.M53171

set_option autoImplicit false
noncomputable section
namespace w581521.Z.w384949
open Matrix w581521.L w581521.w234091.w763171
open w581521.w964983 (w379299)
open NormedSpace (exp)

theorem mid : w670544 := fun D U y₁ h y hy => by
  obtain ⟨Y, m, p, rfl⟩ := w777968 h.1 (w383338 h.2.1) (w922871 h.2.2) hy.1 hy.2
  have h1 := w915505 h.1
  have s2 := w310680 h1.1
  have w169351 : ∀ Z, w728383 D.L y₁ Z → w178655 D.L y₁ * exp (ad D.L ℝ Z) = exp (-ad D.L ℝ Z) * w178655 D.L y₁ := fun Z q =>
    calc _ = w178655 D.L y₁ * (exp (ad D.L ℝ Z) * w178655 D.L y₁) * w178655 D.L y₁ := by rw [mul_assoc, mul_assoc, s2, mul_one]
      _ = _ := by rw [(q.ex h1).2.1, ← mul_assoc, s2, one_mul]
  have w425014 : w379299 D (w178655 D.L y₁) := ⟨⟨isUnit_det_of_right_inverse s2, w582246 h1.1⟩, fun x hx => by
    obtain ⟨Z, -, q, rfl⟩ := w777968 (V := ⊤) h.1 (fun _ _ _ _ => trivial) (fun _ _ => trivial) hx trivial
    rw [mulVec_mulVec, w169351 Z q, ← mulVec_mulVec, w805931, ← w846479]
    exact w421469 _ h.1⟩
  have w022064 := w562004 (w445618 D Y) w425014
  refine ⟨_, w022064, ?_, by rw [← mulVec_mulVec, w805931], fun x hx => ⟨w022064.2 x hx.1, ?_⟩⟩
  · rw [mul_assoc, ← mul_assoc (w178655 D.L y₁), w169351 Y p, mul_assoc, s2, mul_one, w755093]
  have a : w178655 D.L y₁ *ᵥ x - y₁ ∈ w398963 U := by
    have e : w178655 D.L y₁ *ᵥ x - y₁ = w178655 D.L y₁ *ᵥ (x - y₁) := by rw [mulVec_sub, w805931]
    rw [e, w178655, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
    exact add_mem hx.2 (Submodule.smul_mem _ _ (w922871 h.2.2 _ (w922871 h.2.2 _ hx.2)))
  have b : ad D.L ℝ Y *ᵥ w178655 D.L y₁ *ᵥ x ∈ w398963 U := by
    rw [← sub_add_cancel (w178655 D.L y₁ *ᵥ x) y₁, mulVec_add]
    exact add_mem (w383338 h.2.1 Y m _ a) (w088957 h m)
  rw [← mulVec_mulVec, ← sub_add_sub_cancel _ (w178655 D.L y₁ *ᵥ x)]
  exact add_mem (w179394 (w383338 h.2.1 Y m) b) a

end w581521.Z.w384949
