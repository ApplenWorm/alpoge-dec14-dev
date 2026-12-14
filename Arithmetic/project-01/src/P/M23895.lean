import Mathlib

set_option autoImplicit false
namespace w872523.P.w188418
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Limits AlgebraicGeometry

theorem v454453 {C : Type 1} [Category.{0} C] [CartesianMonoidalCategory C] {G H : Grp C} (T : C) (f : G.X ⟶ H.X)
    (e1 : ∀ a b : 𝟙_ C ⟶ H.X, (∀ P : T ⟶ _, P ≫ a = P ≫ b) → a = b) (e2 : ∀ a b : G.X ⊗ G.X ⟶ H.X, (∀ P : T ⟶ _, P ≫ a = P ≫ b) → a = b)
    (h : ∀ P Q : T ⟶ G.X, (P * Q) ≫ f = P ≫ f * Q ≫ f) : ∃ f' : G ⟶ H, f'.hom.hom = f := by
  have : IsMonHom f :=
    { one_hom := e1 _ _ fun P => by
        have := h 1 1
        rw [_root_.mul_one, left_eq_mul, Hom.one_def, Hom.one_def, Category.assoc] at this
        rwa [toUnit_unique P (toUnit T)]
      mul_hom := e2 _ _ fun P => by
        have := h (P ≫ fst _ _) (P ≫ snd _ _)
        rw [Hom.mul_def, Hom.mul_def, lift_comp_fst_snd, ← lift_map, lift_comp_fst_snd] at this
        simpa only [Category.assoc] using this }
  exact ⟨Grp.homMk f, rfl⟩

theorem up {S T : Scheme.{0}} (s : T ⟶ S) {i : T ⟶ T} (hi : i = 𝟙 T) (G : Grp (Over S)) :
    ∃ u : (Over.mk s ⟶ G.X) ≃* (Over.mk i ⟶ ((Over.pullback s).mapGrp.obj G).X), ∀ P, (u P).left ≫ pullback.fst _ _ = P.left := by
  subst hi
  let c : Over.mk (𝟙 T) ⟶ (Over.pullback s).obj (Over.mk s) := Over.homMk (pullback.lift (𝟙 _) (𝟙 _) rfl) (pullback.lift_snd _ _ _)
  have k : ∀ P : Over.mk s ⟶ G.X, (c ≫ (Over.pullback s).map P).left ≫ pullback.fst G.X.hom s = P.left := fun P =>
    (Category.assoc _ _ _).trans ((congrArg (c.left ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((pullback.lift_fst_assoc _ _ _ _).trans (Category.id_comp _)))
  exact ⟨{
    toFun := fun P => c ≫ (Over.pullback s).map P
    invFun := fun Q => Over.homMk (Q.left ≫ pullback.fst G.X.hom s) ((Category.assoc _ _ _).trans ((congrArg (Q.left ≫ ·)
      pullback.condition).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s) (Over.w Q)).trans (Category.id_comp _)))))
    left_inv := fun P => Over.OverMorphism.ext (k P)
    right_inv := fun Q => Over.OverMorphism.ext (pullback.hom_ext (k _) ((Over.w _).trans (Over.w Q).symm))
    map_mul' := fun P Q => (congrArg (c ≫ ·) ((Over.pullback s).map_mul P Q)).trans
      (MonObj.comp_mul (M := ((Over.pullback s).mapGrp.obj G).X) c _ _) }, k⟩

theorem w855606 {C : Type 1} [Category.{0} C] [CartesianMonoidalCategory C] {G H : Grp C} {f f' : G ⟶ H} (h : f.hom.hom = f'.hom.hom) : f = f' :=
  Grp.hom_ext _ _ h
theorem v387158 {C : Type 1} [Category.{0} C] [CartesianMonoidalCategory C] {G H : Grp C} (f : G ⟶ H) {T : C} (P Q : T ⟶ G.X) :
    (P * Q) ≫ f.hom.hom = P ≫ f.hom.hom * Q ≫ f.hom.hom := MonObj.mul_comp P Q f.hom.hom
end w872523.P.w188418
