import P.M17225

namespace w239205.T

open CategoryTheory AlgebraicGeometry Matrix w217432
variable {f f' : ℂ → ℂ → ℂ}
namespace w413733

theorem w201548 {Y : Scheme.{0}} (σ : ℂ →+* ℂ) (x : Spec (.of ℂ) ⟶ Y) (U : Y.Opens)
    (h' : ⊤ ≤ (v790910.w756521 σ ≫ x) ⁻¹ᵁ U) :
    ⊤ ≤ x ⁻¹ᵁ U ∧ ∀ s, v790910.ev (v790910.w756521 σ ≫ x) U s = σ (v790910.ev x U s) := by
  have h : ⊤ ≤ x ⁻¹ᵁ U := fun y _ => by
    have := h' (Set.mem_univ y)
    have e : v790910.w756521 σ y = y := Subsingleton.elim (α := PrimeSpectrum ℂ) _ _
    change x (v790910.w756521 σ y) ∈ U at this
    rwa [e] at this
  refine ⟨h, fun s => ?_⟩
  rw [v790910.ev, v790910.ev, dif_pos h', dif_pos h,
    ← Scheme.Hom.appLE_comp_appLE (v790910.w756521 σ) x _ ⊤ ⊤ h le_rfl]
  exact congrArg (fun g => g.hom (x.appLE _ ⊤ h s))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom σ))

end w413733

end w239205.T
