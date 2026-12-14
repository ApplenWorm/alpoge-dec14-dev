import P.M79234

set_option autoImplicit false
namespace w399838.w561525.w749787
open w581521 w581521.w063846 Matrix w581521.L w581521.w569026.w544176
variable {H D : w063846} {φ : Matrix (Fin D.n) (Fin H.n) ℚ}
theorem v451631 (a : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (x : w295602 H.n ℝ) : ad D.L ℝ (w343542 φ *ᵥ x) * w343542 φ = w343542 φ * ad H.L ℝ x := by
  induction (w889875 : x ∈ _) using Submodule.span_induction with
  | mem x b =>
    obtain ⟨x, -, rfl⟩ := b
    rw [w506176, w691207, w691207, ← w932100, ← a, w932100]
  | zero => simp [w611040]
  | add x z _ _ a b => rw [mulVec_add, w512220, w512220, w190283 a b]
  | smul c x _ a => rw [mulVec_smul, w758509, w758509, w102928 c a]
end w399838.w561525.w749787
