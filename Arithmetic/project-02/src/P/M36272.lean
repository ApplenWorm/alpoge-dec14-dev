import P.M38506
import P.M26622

namespace w630365.w167906

open CategoryTheory AlgebraicGeometry MonObj MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace w685394

variable {K : w186652} (t : ℕ)

abbrev v062134 : Type := Abelianization (FreeGroup (Fin t))

abbrev w593393 (K : w186652) : Over (Spec (.of K)) :=
  (Spec (.of (MonoidAlgebra K (v062134 t)))).asOver (Spec (.of K))

def w283393 (R : Type) [CommRing R] : (Fin t → Rˣ) ≃* (v062134 t →* R) where
  toFun u := (Units.coeHom R).comp (Abelianization.lift (FreeGroup.lift u))
  invFun φ j := φ.toHomUnits (Abelianization.of (FreeGroup.of j))
  left_inv u := funext fun j => Units.ext (by simp)
  right_inv φ := by
    ext
    simp
  map_mul' u v := by
    ext
    simp

def w690131 {R : Type} [CommRing R] (i : K →+* R) (u : Fin t → Rˣ) : MonoidAlgebra K (v062134 t) →+* R :=
  MonoidAlgebra.liftNCRingHom i (w283393 t R u) fun _ _ => Commute.all _ _

theorem w838770 {R S : Type} [CommRing R] [CommRing S] (i : K →+* R) (f : R →+* S) (u : Fin t → Rˣ) :
    w690131 t (f.comp i) (fun j => Units.map (f : R →* S) (u j)) = f.comp (w690131 t i u) := by
  refine MonoidAlgebra.ringHom_ext (fun a => ?_) fun m => ?_
  · simp [w690131]
  · have h : w283393 t S (fun j => Units.map (f : R →* S) (u j)) = (f : R →* S).comp (w283393 t R u) := by
      ext
      simp [w283393]
    simp [w690131, h]

def w594519 {R : Type} [CommRing R] (i : K →+* R) : (Fin t → Rˣ) ≃* (Over.mk (w756521 i) ⟶ w593393 t K) :=
  letI := i.toAlgebra
  (w283393 t R).trans ((MonoidAlgebra.liftMulEquiv (R := K) (M := v062134 t) (A := R)).trans Spec.mapMulEquiv)

theorem w370434 {R : Type} [CommRing R] (i : K →+* R) (u : Fin t → Rˣ) :
    (w594519 t i u).left = Spec.map (CommRingCat.ofHom (w690131 t i u)) := by
  letI := i.toAlgebra
  have h : (w594519 t i u).left = Spec.map (CommRingCat.ofHom
      (MonoidAlgebra.lift K R (v062134 t) (w283393 t R u)).toRingHom) := rfl
  rw [h]
  congr 2

section Product

variable {Y M N : Over (Spec (.of K))} [MonObj M] [MonObj N]

def v915541 : (Y ⟶ M ⊗ N) ≃* (Y ⟶ M) × (Y ⟶ N) where
  toFun P := (P ≫ fst M N, P ≫ snd M N)
  invFun Q := lift Q.1 Q.2
  left_inv P := by simp
  right_inv Q := by simp
  map_mul' P Q := Prod.ext (MonObj.mul_comp _ _ _) (MonObj.mul_comp _ _ _)

end Product

variable (A : w864268 K)

def v586606 : w167906 K where
  toGrp := A.toGrp ⊗ Grp.mk (w593393 t K)
  comm := inferInstanceAs (IsCommMonObj (A.X ⊗ w593393 t K))
  base := A
  proj := fst _ _
  t := t
  w208618 i := v915541.symm.toMonoidHom.comp ((MonoidHom.inr _ _).comp (w594519 t i).toMonoidHom)
  w690486 {R S} _ _ i f u := by
    let h : Over.mk (w756521 (f.comp i)) ⟶ Over.mk (w756521 i) := Over.homMk (w756521 f)
      (Spec.map_comp (CommRingCat.ofHom i) (CommRingCat.ofHom f)).symm
    have hτ : h ≫ w594519 t i u = w594519 t (f.comp i) fun j => Units.map (f : R →* S) (u j) := by
      apply Over.OverMorphism.ext
      rw [Over.comp_left, w370434, w370434, w838770]
      exact (Spec.map_comp (CommRingCat.ofHom (w690131 t i u)) (CommRingCat.ofHom f)).symm
    have key : h ≫ lift (1 : Over.mk (w756521 i) ⟶ A.X) (w594519 t i u) =
        lift (1 : Over.mk (w756521 (f.comp i)) ⟶ A.X) (w594519 t (f.comp i) fun j => Units.map (f : R →* S) (u j)) := by
      rw [comp_lift, MonObj.comp_one, hτ]
    have := congrArg CommaMorphism.left key
    exact this.symm
  w722683 i _ _ hab := (w594519 t i).injective (congrArg Prod.snd (v915541.symm.injective hab))
  exact i P := by
    constructor
    · intro hP
      refine ⟨(w594519 t i).symm (P ≫ snd _ _), ?_⟩
      apply v915541.injective
      simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply, MonoidHom.inr_apply,
        MulEquiv.apply_symm_apply]
      exact Prod.ext hP.symm rfl
    · rintro ⟨u, rfl⟩
      exact congrArg Prod.fst (v915541.apply_symm_apply ((1 : _ ⟶ A.X), w594519 t i u))
  w742584 x := ⟨⊤, (⊤ : A.X.left.Opens).ι ≫ (lift (𝟙 A.X) (toUnit A.X ≫ η[w593393 t K])).left, trivial, by
    change _ ≫ _ ≫ (fst A.X (w593393 t K)).left = _
    rw [← Over.comp_left, lift_fst, Over.id_left, Category.comp_id]⟩

end w685394

open w685394 in
theorem w630514 : w685394 := fun _ A t => ⟨v586606 t A, rfl, rfl⟩

end

end w630365.w167906
