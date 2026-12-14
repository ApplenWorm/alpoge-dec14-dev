import P.M09421

namespace w595962

open w807688 CategoryTheory Limits AlgebraicGeometry MvPolynomial MonoidalCategory CartesianMonoidalCategory
  TensorProduct

variable {K : w870640} {A : w589644 K} {ι : Type} {c : w874488 A.X ι} {O : ValuationSubring K}
  {G : Over (Spec (.of O))} {j : A.X.left ⟶ G.left}

structure w475692 (c : w874488 A.X ι) (G : Over (Spec (.of O))) (j : A.X.left ⟶ G.left) : Prop where
  proper : IsProper G.hom
  flat : Flat G.hom
  w630204 : IsPullback j A.X.hom G.hom (w756521 O.subtype)
  points : ∀ (F : Type) [Field F] (i : K →+* F) (R : Subring F) [IsLocalRing R] (P : w300491 A i), (∀ a ∈ O, i a ∈ R) →
    ((∃ Q : Spec (.of R) ⟶ G.left, w756521 R.subtype ≫ Q = P.v207258 ≫ j) ↔
      ∃ x, c.w375031 P.v207258 x ∧ v129616 R x 1)
  w961102 : ∀ y : G.left, ∃ (U : G.left.Opens) (k : ι) (φ : MvPolynomial ι O →+* Γ(G.left, U)), y ∈ U ∧
    IsAffineOpen U ∧ Function.Surjective φ ∧ j ⁻¹ᵁ U = c.domain k ∧ ∀ (F : Type) [Field F] (i : K →+* F) (P : w300491 A i) x,
      c.w375031 P.v207258 x → x k = 1 → ∀ p, ev (P.v207258 ≫ j) U (φ p) = eval₂ (i.comp O.subtype) x p

open MonObj in
def w238733 (j : A.X.left ⟶ G.left) (d : G ⊗ G ⟶ G) : Prop := ∀ {T : Over (Spec (.of K))} (P Q : T ⟶ A.X)
  (s : T.left ⟶ (G ⊗ G).left), s ≫ (fst G G).left = P.left ≫ j → s ≫ (snd G G).left = Q.left ≫ j →
    s ≫ d.left = (P / Q).left ≫ j

end w595962
