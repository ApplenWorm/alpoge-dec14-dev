import P.M11475

noncomputable section

namespace w439130.w611278.w732448

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField w681870

namespace w437805

open scoped Obj

theorem w591982 {X Y : Scheme.{0}} (f : X ⟶ Y) (A : Over X) (G : Grp (Over Y))
    (u v : (Over.map f).obj A ⟶ G.X) :
    (Over.mapPullbackAdj f).homEquiv A G.X (u * v) =
      (Over.mapPullbackAdj f).homEquiv A G.X u * (Over.mapPullbackAdj f).homEquiv A G.X v := by
  simp only [Adjunction.homEquiv_unit, Functor.map_mul, MonObj.comp_mul]

end w437805

theorem w437805 : w118625 := by
  intro R S _ _ e G Y y y' h
  subst h
  refine ⟨MulEquiv.symm
    { toEquiv := (Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom e))).homEquiv (Over.mk y) G.X
      map_mul' := fun u v => w437805.w591982 _ (Over.mk y) G u v }, fun P => ?_⟩
  rfl

end w439130.w611278.w732448
