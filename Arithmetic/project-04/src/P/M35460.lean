import P.M69038
import P.M73626
set_option autoImplicit false

namespace w803620.w734342

theorem w190975 (w857491 : w803620.w896348) : w803620.w224932 := by
  intro k Ω R _ _ _ _ _ _ _ _ fg w281695 r ψ w448229 Λ _ L _ _ _ _ ι hp
  classical
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have li := (w857491.2 Ω R fg w281695 L (Λ × Fin r) ι hp).2.2.2.2.1 _ ψ w448229.2.1
  have ne := w793071.w723057 (fun z b => ι z (ψ b)) ⟨0, w448229.1⟩ li
  have hF : ∀ π : Equiv.Perm (Λ × Fin r), (∏ l, w793071.w601501 (fun z b => ι z (ψ b)) fun a => π (l, a)) /
      (∏ l, w793071.w601501 (fun z b => ι z (ψ b)) fun a => (l, a)) ∈ (Φ k ψ ι).toSubfield := fun π =>
    IntermediateField.subset_adjoin k _ ⟨π, rfl⟩
  refine ⟨w793071.w573971 ne (fun x => x) Function.injective_id _, fun Λ' _ e => IntermediateField.adjoin_le_iff.2 ?_, fun w905775 e =>
    w793071.v761929 ⟨0, w448229.1⟩ ne hF w905775 e (⨆ i, (ι (e i)).fieldRange).toSubfield fun i b =>
      le_iSup (fun i => (ι (e i)).fieldRange) i ⟨ψ b, rfl⟩⟩
  rintro _ ⟨π, rfl⟩
  exact w793071.v121055 ⟨0, w448229.1⟩ ne hF e e.injective π

end w803620.w734342
