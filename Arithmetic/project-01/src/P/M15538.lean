import Mathlib

set_option autoImplicit false
noncomputable section
namespace w872523.P.w819151

section
open CategoryTheory AlgebraicGeometry MonObj MonoidalCategory CartesianMonoidalCategory Limits
variable {K : Type} (Ω : Type) [Field K] [Field Ω] [Algebra K Ω]

abbrev v749107 : CategoryTheory.Over (Spec (.of K)) :=
  CategoryTheory.Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))

theorem w889743 [IsAlgClosed Ω] {T Y : CategoryTheory.Over (Spec (.of K))} [LocallyOfFiniteType T.hom] [IsReduced T.left]
    [IsSeparated Y.hom] {u v : T ⟶ Y} (h : ∀ P : v749107 Ω ⟶ T, P ≫ u = P ≫ v) : u = v := by
  have : JacobsonSpace T.left := LocallyOfFiniteType.jacobsonSpace T.hom
  apply CategoryTheory.Over.OverMorphism.ext
  refine ext_of_fromSpecResidueField_eq u.left v.left Y.hom (closedPoints T.left) ?_ (fun x hx => ?_)
    ((CategoryTheory.Over.w u).trans (CategoryTheory.Over.w v).symm)
  · rw [dense_iff_closure_eq, closure_closedPoints]
  · have : IsClosedImmersion (T.left.fromSpecResidueField x) := isClosed_singleton_iff_isClosedImmersion.1 hx
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (T.left.fromSpecResidueField x ≫ T.hom)
    have w785716 : LocallyOfFiniteType (Spec.map φ) := by rw [hφ]; infer_instance
    have ft' : φ.hom.FiniteType := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 w785716
    let _ : Algebra K (T.left.residueField x) := φ.hom.toAlgebra
    have : Algebra.FiniteType K (T.left.residueField x) := ft'
    have : Module.Finite K (T.left.residueField x) := finite_of_finite_type_of_isJacobsonRing _ _
    let ψ : T.left.residueField x →ₐ[K] Ω := IsAlgClosed.lift
    let s : Spec (.of Ω) ⟶ Spec (T.left.residueField x) := Spec.map (CommRingCat.ofHom ψ.toRingHom)
    have : Epi s := Flat.epi_of_flat_of_surjective _
    rw [← cancel_epi s, ← Category.assoc, ← Category.assoc]
    exact congrArg CommaMorphism.left (h (CategoryTheory.Over.homMk (s ≫ T.left.fromSpecResidueField x) (by
      change (s ≫ _) ≫ _ = Spec.map _
      rw [Category.assoc, ← hφ]
      exact (Spec.map_comp _ _).symm.trans (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext ψ.commutes))))))

theorem w405162 [IsAlgClosed Ω] {X Y : CategoryTheory.Over (Spec (.of K))} [GrpObj X] [GrpObj Y] [IsProper X.hom]
    [GeometricallyIntegral X.hom] [IsSeparated Y.hom] (f : X ⟶ Y)
    (h : ∀ P Q : v749107 Ω ⟶ X, (P * Q) ≫ f = (P ≫ f) * (Q ≫ f)) : IsMonHom f := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsIntegral X.left := GeometricallyIntegral.geometrically_isIntegral (f := X.hom) (𝟙 _) (𝟙 _) X.hom (.of_id_fst)
  have : IsIntegral (X ⊗ X).left := inferInstanceAs (IsIntegral (pullback X.hom X.hom))
  have : LocallyOfFiniteType (X ⊗ X).hom := inferInstanceAs (LocallyOfFiniteType (pullback.fst X.hom X.hom ≫ X.hom))
  have m : μ[X] ≫ f = (f ⊗ₘ f) ≫ μ[Y] := w889743 Ω fun P => by
    have := h (P ≫ fst _ _) (P ≫ snd _ _)
    rw [Hom.mul_def, Hom.mul_def, ← comp_lift, lift_fst_snd, Category.comp_id, Category.assoc] at this
    rw [this, ← Category.assoc]
    congr 1
    ext <;> simp
  refine ⟨?_, m⟩
  have k : ((η[X] * η[X] : _ ⟶ X)) ≫ f = (η[X] ≫ f) * (η[X] ≫ f) := by
    rw [Hom.mul_def, Hom.mul_def, Category.assoc, m, ← Category.assoc, lift_map]
  have o : (η[X] : _ ⟶ X) = 1 := by rw [Hom.one_def, toUnit_unit, Category.id_comp]
  have o' : (η[Y] : _ ⟶ Y) = 1 := by rw [Hom.one_def, toUnit_unit, Category.id_comp]
  rw [o']
  rw [o, _root_.mul_one] at k
  rw [o]
  exact left_eq_mul.1 k

theorem v134199 [IsAlgClosed Ω] {G H : Grp (CategoryTheory.Over (Spec (.of K)))} [IsProper G.X.hom]
    [GeometricallyIntegral G.X.hom] [IsSeparated H.X.hom] (f : G.X ⟶ H.X)
    (h : ∀ P Q : v749107 Ω ⟶ G.X, (P * Q) ≫ f = (P ≫ f) * (Q ≫ f)) : ∃ u : G ⟶ H, u.hom.hom = f :=
  have := w405162 Ω f h
  ⟨Grp.homMk f, rfl⟩

theorem w013012 {G H : Grp (CategoryTheory.Over (Spec (.of K)))} {u v : G ⟶ H} (h : u.hom.hom = v.hom.hom) : u = v :=
  Grp.hom_ext _ _ h

theorem v490268 {G H : Grp (CategoryTheory.Over (Spec (.of K)))} (u : G ⟶ H) {T : CategoryTheory.Over (Spec (.of K))}
    (P Q : T ⟶ G.X) : (P * Q) ≫ u.hom.hom = (P ≫ u.hom.hom) * (Q ≫ u.hom.hom) := MonObj.mul_comp _ _ _

theorem w749974 [IsAlgClosed Ω] {G H : Grp (CategoryTheory.Over (Spec (.of K)))} [IsProper G.X.hom]
    [GeometricallyIntegral G.X.hom] [IsProper H.X.hom] [GeometricallyIntegral H.X.hom] (u v : G ⟶ H) :
    ∃ w : G ⟶ H, w.hom.hom = u.hom.hom * v.hom.hom := by
  have : IsCommMonObj H.X := isCommMonObj_of_isProper_of_geometricallyIntegral H.X
  refine v134199 Ω _ fun P Q => ?_
  rw [MonObj.comp_mul, MonObj.comp_mul, MonObj.comp_mul, v490268, v490268]
  exact mul_mul_mul_comm _ _ _ _
end

end w872523.P.w819151
