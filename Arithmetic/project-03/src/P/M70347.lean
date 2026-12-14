import P.M11475

noncomputable section
namespace w439130.w611278.w732448
open CategoryTheory AlgebraicGeometry NumberField w681870

def w772239 : Prop := ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (A : w864268 K)
  (O : ValuationSubring K) (G : w873680 O), IsProper G.X.hom → Flat G.X.hom →
    Nonempty (Grp.mk A.toOver ≅ v288993 O.subtype G) → GeometricallyConnected G.X.hom

def w713608 : Prop := ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : w864268 K)
  (𝒩 : w611878 A (𝓞 K)) (law : GrpObj (Over.mk 𝒩.hom)), IsProper 𝒩.hom → w408901 𝒩 law →
    GeometricallyIntegral 𝒩.hom ∧ w478529 𝒩

def w984287 : Prop := w257916 → w118625 → w731238 → w772239 → w713608

end w439130.w611278.w732448
