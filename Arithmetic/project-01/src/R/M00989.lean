import Mathlib
import R.M92840
import R.M28118
import R.M14291
import R.M86160
import R.M97060
import R.M29553
import R.M17710

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

variable {X : Scheme.{u}} {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k))

private theorem w913673 {a : ℕ∞} (h : ¬ ((2 : ℕ) : ℕ∞) ≤ a) : a ≤ 1 := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · exact absurd le_top h
  · obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp ha
    have hm : ¬ (2 ≤ m) := fun hh => h (by exact_mod_cast hh)
    have hm1 : m ≤ 1 := by omega
    exact_mod_cast hm1

theorem w379128 {V : X.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : w624375 p V n) (j : Fin n) (y : X) (hy : y ∈ V)
    (hmem : c.v724479 j ∈ (hV.primeIdealOf ⟨y, hy⟩).asIdeal) :
    (X.presheaf.germ V y hy).hom (c.v724479 j) ∉
      IsLocalRing.maximalIdeal (X.presheaf.stalk y) ^ 2 := by
  classical
  let w048734 : Algebra (w543347 k n) Γ(X, V) := c.algebra
  have w339112 : Algebra.Etale (w543347 k n) Γ(X, V) :=
    w624375.w295334 c hV
  let w595158 : Algebra Γ(X, V) (X.presheaf.stalk y) :=
    (X.presheaf.germ V y hy).hom.toAlgebra
  have hloc : IsLocalization (hV.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl
      (X.presheaf.stalk y) := hV.isLocalization_stalk ⟨y, hy⟩
  have hreg : IsRegularLocalRing (X.presheaf.stalk y) :=
    w550799 k n Γ(X, V)
      (hV.primeIdealOf ⟨y, hy⟩).asIdeal (X.presheaf.stalk y)
  have w721131 : ∀ i : Fin n, w721974 k n Γ(X, V) i = c.v724479 i := fun i =>
    w624375.w162317 c i
  have w513829 : ∀ i ∈ ({j} : Finset (Fin n)),
      w721974 k n Γ(X, V) i ∈ (hV.primeIdealOf ⟨y, hy⟩).asIdeal := by
    intro i hi
    have hij : i = j := Finset.mem_singleton.mp hi
    rw [hij, w721131 j]
    exact hmem
  have w817069 : ∀ i ∈ ({j} : Finset (Fin n)),
      algebraMap Γ(X, V) (X.presheaf.stalk y) (w721974 k n Γ(X, V) i)
        ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk y) := by
    intro i hi
    have hij : i = j := Finset.mem_singleton.mp hi
    rw [hij, w721131 j]
    exact (w684228 hV y hy (c.v724479 j)).mpr hmem
  have hli := w743373 k n Γ(X, V)
    (hV.primeIdealOf ⟨y, hy⟩).asIdeal (X.presheaf.stalk y) ({j} : Finset (Fin n)) w513829 w817069
  have hnot := IsRegularLocalRing.w022479
    (fun i : {x : Fin n // x ∈ ({j} : Finset (Fin n))} =>
      algebraMap Γ(X, V) (X.presheaf.stalk y) (w721974 k n Γ(X, V) (i : Fin n)))
    (fun i => w817069 (i : Fin n) i.2) hli ⟨j, Finset.mem_singleton_self j⟩
  intro hcon
  have h2 : algebraMap Γ(X, V) (X.presheaf.stalk y) (w721974 k n Γ(X, V) j)
      ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk y) ^ 2 := by
    rw [w721131 j]
    exact hcon
  exact hnot h2

private theorem w111769 {V : X.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : w624375 p V n) (S : Finset (Fin n)) (j : Fin n) (hj : j ∈ S) (D : X.IdealSheafData)
    (hD : w360251 D V = c.w230504 S) (y : X) (hy : y ∈ V) :
    w900427 D y ≤ 1 := by
  classical
  by_cases w336925 : y ∈ D.support
  · have w732136 : (X.presheaf.germ V y hy).hom (c.v724479 j) ∈ w787969 D y := by
      refine w733985 D y ⟨V, hV⟩ hy ?_
      rw [w624375.w301477 c hV D S hD]
      exact Ideal.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩
    have hmax : w787969 D y ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk y) :=
      (w049242 D y).mp w336925
    have hmem : c.v724479 j ∈ (hV.primeIdealOf ⟨y, hy⟩).asIdeal :=
      (w684228 hV y hy (c.v724479 j)).mp (hmax w732136)
    refine w913673 ?_
    intro h2
    rw [w159193] at h2
    exact w379128 p hV c j y hy hmem (h2 w732136)
  · rw [(w392610 D y).mpr w336925]
    exact zero_le_one

theorem w187249 {V : X.Opens}
    (hV : IsAffineOpen V) {n : ℕ} (c : w624375 p V n) (j : Fin n) (D : X.IdealSheafData)
    (hD : w360251 D V = c.w230504 {j}) (y : X) (hy : y ∈ V) :
    w900427 D y ≤ 1 :=
  w111769 p hV c {j} j (Finset.mem_singleton_self j) D hD y hy

theorem w583170 {V : X.Opens}
    (hV : IsAffineOpen V) {n : ℕ} (c : w624375 p V n) (j : Fin n) (D : X.IdealSheafData)
    (hD : w360251 D V = c.w230504 {j}) (y : X) (hy : y ∈ V) (w336925 : y ∈ D.support) :
    w900427 D y = 1 :=
  le_antisymm (w111769 p hV c {j} j (Finset.mem_singleton_self j) D hD y hy)
    ((w723165 D y).mpr w336925)

theorem w403455 {V : X.Opens}
    (hV : IsAffineOpen V) {n : ℕ} (c : w624375 p V n) (S : Finset (Fin n)) (j : Fin n)
    (hj : j ∈ S) (D : X.IdealSheafData) (hD : w360251 D V = c.w230504 S)
    (y : X) (hy : y ∈ V) :
    w900427 D y ≤ 1 :=
  w111769 p hV c S j hj D hD y hy

theorem w070320 {V : X.Opens}
    (hV : IsAffineOpen V) {n : ℕ} (c : w624375 p V n) (S : Finset (Fin n)) (j : Fin n)
    (hj : j ∈ S) (D : X.IdealSheafData) (hD : w360251 D V = c.w230504 S)
    (y : X) (hy : y ∈ V) (w336925 : y ∈ D.support) :
    w900427 D y = 1 :=
  le_antisymm (w111769 p hV c S j hj D hD y hy)
    ((w723165 D y).mpr w336925)

end w947660
