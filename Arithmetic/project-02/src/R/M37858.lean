import Mathlib
import R.M61719
import R.M66304
import R.M97060
import R.M29553
import R.M99909
import R.M80962
import R.M91027
import R.M49351
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

def w541426 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (P : Scheme.{u})
      (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
      [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
      (A : P.IdealSheafData) (μ : ℕ), 1 ≤ μ →
    w829169 k p A μ →
    (∀ x : ↥P, w900427 A x ≤ (μ : ℕ∞)) →
    ∀ (N : List P.IdealSheafData) (H₁ H₂ : P.IdealSheafData),
      w059955 p (H₁ :: N) → w059955 p (H₂ :: N) →
      w636910 k p A μ H₁ → w636910 k p A μ H₂ →
      ∃ (V : Scheme.{u}) (ψ₁ ψ₂ : V ⟶ P) (_ : AlgebraicGeometry.Etale ψ₁)
        (_ : AlgebraicGeometry.Etale ψ₂)
        (_ : AlgebraicGeometry.QuasiCompact (ψ₁ ≫ p))
        (hft : AlgebraicGeometry.LocallyOfFiniteType (ψ₁ ≫ p)),
        ψ₁ ≫ p = ψ₂ ≫ p ∧
        w185976 A μ ⊆ Set.range ψ₁.base ∧
        w185976 A μ ⊆ Set.range ψ₂.base ∧
        A.comap ψ₁ = A.comap ψ₂ ∧
        H₁.comap ψ₁ = H₂.comap ψ₂ ∧
        N.map (fun D => D.comap ψ₁) = N.map (fun D => D.comap ψ₂) ∧
        (@w054139 k _ _ V (ψ₁ ≫ p) hft (A.comap ψ₁) μ).subschemeι ≫ ψ₁ =
          (@w054139 k _ _ V (ψ₁ ≫ p) hft (A.comap ψ₁) μ).subschemeι ≫ ψ₂

def w698895 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (V : Scheme.{u})
      (q : V ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
      [AlgebraicGeometry.LocallyOfFiniteType q]
      (A' : V.IdealSheafData) (μ : ℕ), 1 ≤ μ →
    ∀ (E' : List V.IdealSheafData) (u : w570236 q A' μ E'),
      (∀ i : ℕ, i ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.v482225 i)) →
      (∀ i : ℕ, i < u.length → ∀ J : (u.v482225 i).IdealSheafData,
        (((u.center i).support : Set ↥(u.v482225 i)) ⊆ ((J.support : Set ↥(u.v482225 i)))) →
        J ≤ u.center i) →
      ∃ c : ∀ i : ℕ, (u.v482225 i).IdealSheafData,
        c 0 = (w054139 k q A' μ).comap u.isoZero.hom ∧
        (∀ i : ℕ, i < u.length →
          w642662 (u.w058096 i) (u.center i) * c (i + 1) =
            (c i).comap (u.w058096 i)) ∧
        (∀ i : ℕ, i < u.length → c i ≤ u.center i)

namespace w938805

structure w223084 : Prop where
  w834672 : w698895.{u}
  w594257 : ∀ (T : w933046.{u}), T.v225906 → ∀ (s : T.v623521) (i : ℕ),
    i < s.length → ∀ x : ↥(s.v482225 i),
      x ∈ (((s.center i).support : Set ↥(s.v482225 i))) →
      (s.w011900 i).base x ∈ w185976 T.ideal T.mult
  w167590 : ∀ (T : w933046.{u}), T.v225906 → ∀ (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.w011900 = q →
      ∀ [AlgebraicGeometry.LocallyOfFiniteType T.w011900]
        [AlgebraicGeometry.LocallyOfFiniteType q],
      w308203 T.base T.w011900 T.ideal T.mult →
      w308203 T.base q (T.ideal.comap h) T.mult
  w535270 : ∀ (V P : Scheme.{u}) (f : V ⟶ P) [AlgebraicGeometry.Etale f]
      [AlgebraicGeometry.IsLocallyNoetherian P],
      topologicalKrullDim ↥P < ⊤ → w217395 V ≤ w217395 P
  w869912 : ∀ (T : w933046.{u}), T.v225906 → ∀ (s : T.v623521) (i : ℕ),
    i ≤ s.length → AlgebraicGeometry.IsLocallyNoetherian (s.v482225 i)
  w669950 : w654021.{u}
  w573490 : ∀ (k : Type u) [Field k] (X : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData),
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ p) →
      ∀ J : X.IdealSheafData,
        (((Z.support : Set ↥X)) ⊆ ((J.support : Set ↥X))) → J ≤ Z
  w222066 : w541426.{u}
  w414253 : ∀ (X' X : Scheme.{u}) (φ : X' ⟶ X) (s' : w129261 X')
      (s : w129261 X), w543961 φ s' s →
      (∀ i : ℕ, i < s.length → (((s.center i).support : Set ↥(s.v482225 i))).Nonempty) →
      (∀ i : ℕ, i < s.length → ∀ x ∈ (((s.center i).support : Set ↥(s.v482225 i))),
        (s.w011900 i).base x ∈ Set.range φ.base) →
      w095652 φ s' s
  w358637 : ∀ (T : w933046.{u}), T.v225906 → ∀ (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.QuasiCompact q],
      h ≫ T.w011900 = q → (T.w140027 Y q h).v225906

end w938805

end w947660

end
