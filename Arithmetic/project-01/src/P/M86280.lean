module
public import P.M48316

@[expose] public section

noncomputable section

namespace w439130.w611278

open CategoryTheory AlgebraicGeometry

namespace w864268

variable {F : Type} [Field F]

private def w694247 (n : ℕ) (N : Matrix (Fin n) (Fin n) ℂ) (M : ℕ) :
    (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
  LinearMap.toContinuousLinearMap (N.mulVecLin ∘ₗ ((M : ℂ)⁻¹ • LinearMap.id))

private theorem w260910 (hD : w605719) (A : w864268 F)
    (σ : F →+* ℂ) {U₀ : A.toOver.left.Opens} (t : Fin A.dim → Γ(A.toOver.left, U₀))
    (u : (Fin A.dim → ℂ) →+ A.v566686 σ) (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ)
    (hM : 0 < M) (hu : w420814 t u) (hN : N.det ≠ 0) (f : A.v777681)
    (V₀ : Set (Fin A.dim → ℂ)) (w846249 : IsOpen V₀) (w713276 : V₀.Nonempty) :
    ∃ (h : (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), V ⊆ V₀ ∧ IsOpen V ∧ V.Nonempty ∧
      DifferentiableOn ℂ h V ∧ A.w754741 (A.w679184 u N M) f h V := by
  obtain ⟨W, hxW, s, hs⟩ := A.toOver.left.presheaf.exists_germ_eq f
  have : Nonempty W := ⟨⟨_, hxW⟩⟩
  set L := w694247 A.dim N M
  refine ⟨fun z ↦ w331436 (Additive.toMul (A.w679184 u N M z)).left W s,
    V₀ ∩ {z | ⊤ ≤ (Additive.toMul (A.w679184 u N M z)).left ⁻¹ᵁ W}, Set.inter_subset_left,
    w846249.inter ((hu.w357069 W s).1.preimage L.continuous), ?_, ?_, ?_⟩
  · obtain ⟨z, hz, w925840⟩ := hD F A σ U₀ t u N M hM hu hN W this V₀ w846249 w713276
    exact ⟨z, hz, w925840⟩
  · exact ((hu.w357069 W s).2.comp L.differentiableOn (fun z hz ↦ hz)).mono
      Set.inter_subset_right
  · exact ⟨W, inferInstance, s, hs, fun z hz ↦ ⟨hz.2, rfl⟩⟩

end w864268

theorem w446031 : w945617 := by
  intro hD F _ A σ U t u N M hM hu hN f V₀ w846249 w713276
  exact A.w260910 hD σ t u N M hM hu hN f V₀ w846249 w713276

end w439130.w611278
