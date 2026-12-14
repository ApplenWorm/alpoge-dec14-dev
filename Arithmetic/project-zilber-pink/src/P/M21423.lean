module
public import P.M24128

@[expose] public section

noncomputable section

namespace w439130.w611278

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Module

structure w864268 (F : Type) [Field F] where
  toOver : Over (Spec (.of F))
  grp : GrpObj toOver
  proper : IsProper toOver.hom
  integral : GeometricallyIntegral toOver.hom

attribute [instance] w864268.grp w864268.proper w864268.integral

namespace w864268

variable {F : Type} [Field F]

abbrev w189154 {R : Type} [CommRing R] (i : F →+* R) : Over (Spec (.of F)) :=
  Over.mk (Spec.map (CommRingCat.ofHom i))

instance (A : w864268 F) : IsCommMonObj A.toOver :=
  isCommMonObj_of_isProper_of_geometricallyIntegral A.toOver

def v566686 (A : w864268 F) {R : Type} [CommRing R] (i : F →+* R) : Type :=
  Additive (w189154 i ⟶ A.toOver)

open MonObj in
instance (A : w864268 F) {R : Type} [CommRing R] (i : F →+* R) : AddCommGroup (A.v566686 i) :=
  inferInstanceAs (AddCommGroup (Additive (w189154 i ⟶ A.toOver)))

def w565484 (A : w864268 F) {R R' : Type} [CommRing R] [CommRing R'] {i : F →+* R}
    {i' : F →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') : A.v566686 i →+ A.v566686 i' where
  toFun P := Additive.ofMul ((Over.homMk (U := w189154 i') (V := w189154 i)
    (Spec.map (CommRingCat.ofHom ψ)) (by
      simp only [Over.mk_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h])) ≫ Additive.toMul P)
  map_zero' := congrArg Additive.ofMul (MonObj.comp_one _)
  map_add' P Q := congrArg Additive.ofMul (MonObj.comp_mul _ (Additive.toMul P) (Additive.toMul Q))

def dim (A : w864268 F) : ℕ := ((topologicalKrullDim A.toOver.left).unbotD 0).toNat

instance (A : w864268 F) : IsIntegral A.toOver.left :=
  GeometricallyIntegral.isIntegral_of_subsingleton A.toOver.hom

abbrev v777681 (A : w864268 F) : Type := A.toOver.left.functionField

instance (A : w864268 F) : Nonempty (⊤ : A.toOver.left.Opens) :=
  ⟨⟨(inferInstance : Nonempty A.toOver.left).some, trivial⟩⟩

instance (A : w864268 F) : Algebra F A.v777681 :=
  ((Scheme.ΓSpecIso (.of F)).inv ≫ A.toOver.hom.appTop ≫
    A.toOver.left.germToFunctionField ⊤).hom.toAlgebra

open Classical in
def w331436 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens)
    (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

structure w420814 {A : w864268 F} {σ : F →+* ℂ} {I : Type} [Fintype I]
    {U : A.toOver.left.Opens} (t : I → Γ(A.toOver.left, U)) (u : (I → ℂ) →+ A.v566686 σ) : Prop where
  surjective : Function.Surjective u
  w357069 : ∀ (V : A.toOver.left.Opens) (s : Γ(A.toOver.left, V)),
    IsOpen {z | ⊤ ≤ (Additive.toMul (u z)).left ⁻¹ᵁ V} ∧
    DifferentiableOn ℂ (fun z => w331436 (Additive.toMul (u z)).left V s)
      {z | ⊤ ≤ (Additive.toMul (u z)).left ⁻¹ᵁ V}
  zero_mem : ⊤ ≤ (Additive.toMul (u 0)).left ⁻¹ᵁ U
  hasFDerivAt : HasFDerivAt (fun z i => w331436 (Additive.toMul (u z)).left U (t i))
    (ContinuousLinearMap.id ℂ (I → ℂ)) 0

def w239166 (A : w864268 F) (σ : F →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) :
    Prop :=
  ∃ (U : A.toOver.left.Opens) (t : Fin A.dim → Γ(A.toOver.left, U))
    (u : (Fin A.dim → ℂ) →+ A.v566686 σ) (N : Matrix (Fin A.dim) (Fin A.dim) ℂ),
    w420814 t u ∧ N.det ≠ 0 ∧
    ∀ v, u (N.mulVec v) = 0 ↔ ∃ m : Fin A.dim ⊕ Fin A.dim → ℤ,
      v = (Matrix.fromCols Ω 1).mulVec fun j => (m j : ℂ)

def w624199 (A : w864268 F) : Prop :=
  ∃ (σ : F →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ), w137641 Ω ∧ A.w239166 σ Ω

section NumberField

variable {K : IntermediateField ℚ (AlgebraicClosure ℚ)}

abbrev w677912 (A : w864268 K) : Type := A.v566686 (algebraMap K (AlgebraicClosure ℚ))

def w465311 (A : w864268 K) (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (hγ : ∀ x : K, γ x = x) : A.w677912 →+ A.w677912 :=
  A.w565484 (γ : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ) (RingHom.ext hγ)

def w432164 (w : HeightOneSpectrum (𝓞 K)) (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (e : AlgebraicClosure ℚ →+* PadicAlgCl p),
    (∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e ((z : K) : AlgebraicClosure ℚ)‖ < 1) ∧
    ∀ z, ‖e z‖ ≤ 1 → ‖e (γ z - z)‖ < 1

def w428201 (A : w864268 K) (w : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∀ (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hγ : ∀ x : K, γ x = x), w432164 w γ →
    ∀ (n : ℕ) (P : A.w677912), (n : 𝓞 K) ∉ w.asIdeal → n • P = 0 → A.w465311 γ hγ P = P

def w784846 (A : w864268 K) (n : ℕ) {L : Type} [Field L] [Algebra K L]
    (j : L →ₐ[K] AlgebraicClosure ℚ) : Prop :=
  ∀ (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hγ : ∀ x : K, γ x = x),
    (∀ x : L, γ (j x) = j x) → ∀ P : A.w677912, n • P = 0 → A.w465311 γ hγ P = P

end NumberField

end w864268

def w765773 {K L E E' : Type} [Field K] [Field L] [Field E] [Field E'] (a : K →+* L) (b : K →+* E)
    (c : L →+* E') (φ : E →+* E') : Prop :=
  φ.comp b = c.comp a ∧
    (letI := b.toAlgebra; letI := c.toAlgebra
      ∀ (n : ℕ) (x : Fin n → E), LinearIndependent K x → LinearIndependent L (φ ∘ x)) ∧
    Subfield.closure (Set.range c ∪ Set.range φ) = ⊤

end w439130.w611278
