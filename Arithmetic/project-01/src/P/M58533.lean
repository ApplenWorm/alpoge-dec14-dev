import P.M46779

namespace w595962

open w807688 NumberField CategoryTheory AlgebraicGeometry

def v718286 {K : w870640} [NumberField K] (A : w589644 K) (w : w793557 K) : Prop :=
  ∃ G : Grp (Over (Spec (.of (w461946 w)))), IsProper G.X.hom ∧ Smooth G.X.hom ∧ GeometricallyConnected G.X.hom ∧
    Nonempty (Grp.mk A.X ≅ (Over.pullback (w756521 (w461946 w).subtype)).mapGrp.obj G)

def w604223 : Prop := ∀ (K : w870640) [NumberField K] (A : w589644 K) (w : w793557 K), w966096 A w ↔ v718286 A w

end w595962
