import P.M45664
import P.M81238

set_option autoImplicit false
namespace w581521.E7.w864864
open w581521.w234091 w581521.w209888

theorem w433644 (lv : F.w249175) (c2 : F.w171972) (m0 : v132643) (w748634 : w276988) : w551677 := by
  intro D C k y M h p
  obtain ⟨k₂, f, e⟩ := R.w955998 lv c2 m0 w748634 h (M := 3 * M) (by omega) ⟨M, rfl⟩
  haveI := h.2.1
  have a : k ≤ k ⊔ k₂ := le_sup_left
  have b : k₂ ≤ k ⊔ k₂ := le_sup_right
  refine ⟨k ⊔ k₂, a, ⟨h.1, inferInstance, a h.2.2.1, fun i j => a (h.2.2.2 i j)⟩, ?_⟩
  rintro u ⟨σ, s, m⟩
  exact w917721 ((C.wf _ _ _ _ m).2.2.2.1 M (3 * M) (by omega) ⟨3, mul_comm _ _⟩)
    (w825642 ⟨3, mul_comm _ _⟩ (e σ (R.w183225.2 fun x hx => s x (b hx)) u m))

end w581521.E7.w864864
