module
public import P.M22121

@[expose] public section

noncomputable section

namespace w439130.w611278

open CategoryTheory AlgebraicGeometry Filter Topology TensorProduct

namespace w864268

variable {F : Type} [Field F]

@[instance_reducible] def w574930 (A : w864268 F) (W : A.toOver.left.Opens) :
    Algebra F Γ(A.toOver.left, W) :=
  ((Scheme.ΓSpecIso (.of F)).inv ≫ A.toOver.hom.appTop ≫
    A.toOver.left.presheaf.map (homOfLE le_top).op).hom.toAlgebra

end w864268

def w984126 : Prop :=
  ∀ (F : Type) [Field F] (A : w864268 F) (σ : F →+* ℂ) (W : A.toOver.left.Opens),
    Nonempty W → IsAffineOpen W →
      letI := σ.toAlgebra
      letI := A.w574930 W
      IsDomain (ℂ ⊗[F] Γ(A.toOver.left, W))

def w192387 : Prop :=
  ∀ (F : Type) [Field F] (A : w864268 F), Algebra.trdeg F A.v777681 ≤ A.dim

def w899485 : Prop :=
  ∀ (F : Type) [Field F] (A : w864268 F) (σ : F →+* ℂ) (W : A.toOver.left.Opens),
    Nonempty W → IsAffineOpen W →
      letI := σ.toAlgebra
      letI := A.w574930 W
      Algebra.trdeg ℂ (ℂ ⊗[F] Γ(A.toOver.left, W)) ≤ A.dim

def w375899 : Prop :=
  ∀ (F : Type) [Field F] (A : w864268 F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.v566686 σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → w864268.w420814 t u →
    N.det ≠ 0 →
    ∀ (W : A.toOver.left.Opens) (_ : Nonempty W), IsAffineOpen W → ∀ z₀ : Fin A.dim → ℂ,
      (∀ᶠ z in 𝓝 z₀, ⊤ ≤ (Additive.toMul (A.w679184 u N M z)).left ⁻¹ᵁ W) →
      ∃ (s : Fin A.dim → Γ(A.toOver.left, W)) (L : (Fin A.dim → ℂ) ≃L[ℂ] (Fin A.dim → ℂ)),
        HasStrictFDerivAt (fun z i =>
          w864268.w331436 (Additive.toMul (A.w679184 u N M z)).left W (s i))
          (L : (Fin A.dim → ℂ) →L[ℂ] (Fin A.dim → ℂ)) z₀

def w089026 : Prop :=
  w984126 → w192387 → w899485

def w676871 : Prop :=
  w984126 → w899485 → w375899 → w733784

end w439130.w611278
