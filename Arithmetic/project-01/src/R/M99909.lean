import Mathlib
import R.M86160
import R.M97060
import R.M62918
import R.M29553
import R.M80962
import R.M88869

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace w947660

section w714669

variable (k : Type u) [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
  [LocallyOfFiniteType p]

def w636910 (A : X.IdealSheafData) (m : ℕ) (H : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧
    ((Disjoint (w185976 A m) (U : Set ↥X) ∧ w360251 H U = ⊤) ∨
      (∃ (n : ℕ) (c : w624375 p U n) (j : Fin n),
        w360251 H U = c.w230504 {j} ∧ w692866 k p A m c j))

theorem w712406 (A : X.IdealSheafData) (m : ℕ) (H : X.IdealSheafData) :
    w636910 k p A m H ↔
      ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧
        ((Disjoint (w185976 A m) (U : Set ↥X) ∧ w360251 H U = ⊤) ∨
          (∃ (n : ℕ) (c : w624375 p U n) (j : Fin n),
            w360251 H U = c.w230504 {j} ∧ w692866 k p A m c j)) :=
  Iff.rfl

end w714669

section w135912

variable {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
  {p : X ⟶ Spec (CommRingCat.of k)} [LocallyOfFiniteType p] [AlgebraicGeometry.Smooth p]

theorem w636910.w151882 {A : X.IdealSheafData} {m : ℕ}
    {H : X.IdealSheafData} (h : w636910 k p A m H) (hm : 1 ≤ m) :
    w185976 A m ⊆ (H.support : Set ↥X) := by
  intro x hx
  obtain ⟨U, hU, hxU, w869464⟩ := h x
  rcases w869464 with ⟨hdisj, -⟩ | ⟨n, c, j, hH, w171211⟩
  · exact absurd hxU (Set.disjoint_left.mp hdisj hx)
  · have hmem : c.v724479 j ∈ (w054139 k p A m).ideal ⟨U, hU⟩ :=
      (w945913 k p A m hU c j).mp w171211
    have w252812 :
        H.ideal ⟨U, hU⟩ = Ideal.span (c.v724479 '' (({j} : Finset (Fin n)) : Set (Fin n))) :=
      c.w301477 hU H {j} hH
    have hle : H.ideal ⟨U, hU⟩ ≤ (w054139 k p A m).ideal ⟨U, hU⟩ := by
      rw [w252812, Finset.coe_singleton, Set.image_singleton, Ideal.span_le,
        Set.singleton_subset_iff]
      exact hmem
    have hst : w787969 H x ≤ w787969 (w054139 k p A m) x := by
      rw [w259104 H x ⟨U, hU⟩ hxU,
        w259104 (w054139 k p A m) x ⟨U, hU⟩ hxU]
      exact Ideal.map_mono hle
    have hx' : x ∈ (w054139 k p A m).support :=
      w240407 k p A hm hx
    rw [w049242] at hx'
    have hfin : x ∈ H.support := by
      rw [w049242]
      exact hst.trans hx'
    exact hfin

end w135912

section Center

theorem w078283 (k : Type u) [Field k] [CharZero k] {P : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (Z A H : P.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (w260515 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p))
    (w155338 : (Z.support : Set ↥P) ⊆ w185976 A μ)
    (hH : w636910 k p A μ H) :
    H ≤ Z := by
  have hsupp : Z.support ≤ H.support := fun x hx =>
    (w155338.trans (hH.w151882 hμ)) hx
  have h3 : H ≤ Scheme.IdealSheafData.vanishingIdeal Z.support :=
    (Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal).mp hsupp
  rwa [w938103 p Z w260515] at h3

end Center

end w947660
