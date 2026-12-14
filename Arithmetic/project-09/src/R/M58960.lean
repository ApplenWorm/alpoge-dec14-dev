import Mathlib
import R.M98547
import R.M66304
import R.M40120
import R.M09965
import R.M97060
import R.M97966
import R.M29553
import R.M95754
import R.M29073
import R.M80962
import R.M91027
import R.M49351
import R.M37858
import R.M19847
import R.M99152
import R.M25883
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

def w587954 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X X₁ : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
      [AlgebraicGeometry.LocallyOfFiniteType p]
      (π : X₁ ⟶ X) (Z : X.IdealSheafData) (E : List X.IdealSheafData),
      w537593 p Z E → w718279 π Z →
      ∀ [AlgebraicGeometry.IsLocallyNoetherian X₁] [AlgebraicGeometry.Smooth (π ≫ p)]
        [AlgebraicGeometry.LocallyOfFiniteType (π ≫ p)]
        (A : X.IdealSheafData) (μ : ℕ), 1 ≤ μ → A ≤ Z ^ μ →
      ∀ A₁ : X₁.IdealSheafData,
        w642662 π Z ^ μ * A₁ = A.comap π →
        (w054139 k p A μ).comap π ≤
          w642662 π Z * w054139 k (π ≫ p) A₁ μ

theorem w923143 {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.Smooth q] {A : V.IdealSheafData}
    {μ : ℕ} {E : List V.IdealSheafData} (u : w570236 q A μ E) (i : ℕ)
    (hi : i ≤ u.length) : AlgebraicGeometry.Smooth (u.w011900 i ≫ q) := by
  revert hi
  induction i with
  | zero =>
    intro _
    have h0 : u.w011900 0 ≫ q = u.isoZero.hom ≫ q := by
      rw [w129261.w019596]
    rw [h0]
    infer_instance
  | succ j ih =>
    intro hj1
    have hj : j < u.length := hj1
    have := ih hj.le
    have hsucc : u.w011900 (j + 1) ≫ q = u.w058096 j ≫ (u.w011900 j ≫ q) := by
      rw [w129261.w877406, Category.assoc]
    rw [hsucc]
    exact w335140 (u.w164846 j hj) (u.w836267 j hj)

private theorem w188408 {X : Scheme.{u}} {b Z : X.IdealSheafData} (h : b ≤ Z) :
    b ≤ Z ^ 1 := by
  rw [pow_one]; exact h

private theorem w976812 {k : Type u} [Field k] {X : Scheme.{u}}
    (p p' : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.LocallyOfFiniteType p']
    (hp : p = p') (I J : X.IdealSheafData) (hI : I = J) (m : ℕ) :
    w054139 k p I m = w054139 k p' J m := by
  subst hp
  subst hI
  rfl

namespace w570236

def w392664 {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} {A : V.IdealSheafData} {μ : ℕ}
    {E : List V.IdealSheafData} (u : w570236 q A μ E)
    (hN : ∀ j : ℕ, j ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.v482225 j))
    (i : ℕ) (hi : i < u.length) (b : (u.v482225 i).IdealSheafData) (hb : b ≤ u.center i) :
    (u.v482225 (i + 1)).IdealSheafData :=
  haveI : AlgebraicGeometry.IsLocallyNoetherian (u.v482225 (i + 1)) := hN (i + 1) hi
  w419789 (u.w058096 i) (u.center i) b 1 (u.w836267 i hi)
    (w188408 hb)

theorem w185375 {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} {A : V.IdealSheafData} {μ : ℕ}
    {E : List V.IdealSheafData} (u : w570236 q A μ E)
    (hN : ∀ j : ℕ, j ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.v482225 j))
    (i : ℕ) (hi : i < u.length) (b : (u.v482225 i).IdealSheafData) (hb : b ≤ u.center i) :
    w642662 (u.w058096 i) (u.center i) * u.w392664 hN i hi b hb =
      b.comap (u.w058096 i) := by
  have : AlgebraicGeometry.IsLocallyNoetherian (u.v482225 (i + 1)) := hN (i + 1) hi
  have h := w270195 (u.w058096 i) (u.center i) b 1
    (u.w836267 i hi) (w188408 hb)
  rw [pow_one] at h
  exact h

theorem w238555 {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} {A : V.IdealSheafData} {μ : ℕ}
    {E : List V.IdealSheafData} (u : w570236 q A μ E)
    (hN : ∀ j : ℕ, j ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.v482225 j))
    (i : ℕ) (hi : i < u.length) (b : (u.v482225 i).IdealSheafData) (hb : b ≤ u.center i)
    (c : (u.v482225 (i + 1)).IdealSheafData)
    (hc : w642662 (u.w058096 i) (u.center i) * c = b.comap (u.w058096 i)) :
    c = u.w392664 hN i hi b hb := by
  have : AlgebraicGeometry.IsLocallyNoetherian (u.v482225 (i + 1)) := hN (i + 1) hi
  have h : w642662 (u.w058096 i) (u.center i) ^ 1 * c = b.comap (u.w058096 i) := by
    rw [pow_one]; exact hc
  exact w088102 (u.w058096 i) (u.center i) b 1 (u.w836267 i hi)
    (w188408 hb) c h

theorem w633889 {k : Type u} [Field k] [CharZero k]
    {V : Scheme.{u}} {q : V ⟶ Spec (CommRingCat.of k)} {A : V.IdealSheafData} {μ : ℕ}
    {E : List V.IdealSheafData} (w424931 : w587954.{u})
    (u : w570236 q A μ E) (hμ : 1 ≤ μ)
    (hN : ∀ j : ℕ, j ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.v482225 j))
    (i : ℕ) (hi : i < u.length)
    [AlgebraicGeometry.Smooth (u.w011900 i ≫ q)]
    [AlgebraicGeometry.LocallyOfFiniteType (u.w011900 i ≫ q)]
    [AlgebraicGeometry.Smooth (u.w011900 (i + 1) ≫ q)]
    [AlgebraicGeometry.LocallyOfFiniteType (u.w011900 (i + 1) ≫ q)]
    (b : (u.v482225 i).IdealSheafData) (hb : b ≤ u.center i)
    (w367314 : b ≤ w054139 k (u.w011900 i ≫ q) (u.ideal i) μ) :
    u.w392664 hN i hi b hb ≤
      w054139 k (u.w011900 (i + 1) ≫ q) (u.ideal (i + 1)) μ := by
  have : AlgebraicGeometry.IsLocallyNoetherian (u.v482225 (i + 1)) := hN (i + 1) hi
  have w812489 : u.w058096 i ≫ (u.w011900 i ≫ q) = u.w011900 (i + 1) ≫ q := by
    rw [← Category.assoc, ← w129261.w877406]
  have : AlgebraicGeometry.Smooth (u.w058096 i ≫ (u.w011900 i ≫ q)) := by
    rw [w812489]; infer_instance
  have : AlgebraicGeometry.LocallyOfFiniteType (u.w058096 i ≫ (u.w011900 i ≫ q)) := by
    rw [w812489]; infer_instance
  have w010422 : u.ideal i ≤ u.center i ^ μ :=
    w545916 (u.w011900 i ≫ q) (u.center i) (u.ideal i) (u.boundary i)
      (u.w164846 i hi) μ (u.w425098 i hi)
  have w146890 := w424931 k (u.v482225 i) (u.v482225 (i + 1)) (u.w011900 i ≫ q) (u.w058096 i)
    (u.center i) (u.boundary i) (u.w164846 i hi) (u.w836267 i hi)
    (u.ideal i) μ hμ w010422 (u.ideal (i + 1)) (u.w723795 i hi)
  have hM : w054139 k (u.w058096 i ≫ (u.w011900 i ≫ q)) (u.ideal (i + 1)) μ =
      w054139 k (u.w011900 (i + 1) ≫ q) (u.ideal (i + 1)) μ :=
    w976812 _ _ w812489 _ _ rfl μ
  rw [hM] at w146890
  have h1 : w642662 (u.w058096 i) (u.center i) * u.w392664 hN i hi b hb =
      b.comap (u.w058096 i) := w185375 u hN i hi b hb
  have hF : w700544 (w642662 (u.w058096 i) (u.center i)) :=
    ((w887372 (u.w058096 i ≫ (u.w011900 i ≫ q)) _).1
      (w371951 (u.w164846 i hi) (u.w836267 i hi))).1
  refine hF.w767688 ?_
  rw [h1]
  exact le_trans (Scheme.IdealSheafData.comap_mono (u.w058096 i) w367314) w146890

end w570236

private def w227484 {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType q]
    {A' : V.IdealSheafData} {μ : ℕ} {E' : List V.IdealSheafData}
    (u : w570236 q A' μ E')
    (hN : ∀ i : ℕ, i ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.v482225 i)) :
    ∀ i : ℕ, (u.v482225 i).IdealSheafData := fun i =>
  Nat.rec (motive := fun j => (u.v482225 j).IdealSheafData)
    ((w054139 k q A' μ).comap u.isoZero.hom)
    (fun j w391106 =>
      if h : j + 1 ≤ u.length then
        @w552426 (u.v482225 (j + 1)) (hN (j + 1) h) (w391106.comap (u.w058096 j))
          (w642662 (u.w058096 j) (u.center j))
      else ⊤) i

private theorem w234936 {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType q]
    {A' : V.IdealSheafData} {μ : ℕ} {E' : List V.IdealSheafData}
    (u : w570236 q A' μ E')
    (hN : ∀ i : ℕ, i ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.v482225 i)) (i : ℕ) :
    w227484 u hN (i + 1) =
      if h : i + 1 ≤ u.length then
        @w552426 (u.v482225 (i + 1)) (hN (i + 1) h)
          ((w227484 u hN i).comap (u.w058096 i))
          (w642662 (u.w058096 i) (u.center i))
      else ⊤ := rfl

private def w565107 {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.Smooth q]
    {A' : V.IdealSheafData} {μ : ℕ} {E' : List V.IdealSheafData}
    (u : w570236 q A' μ E') (i : ℕ) (hi : i ≤ u.length) : (u.v482225 i).IdealSheafData :=
  haveI := w923143 u i hi
  w054139 k (u.w011900 i ≫ q) (u.ideal i) μ

theorem w072840 (h : w587954.{u}) :
    w698895.{u} := by
  intro k _ _ V q _ _ A' μ hμ E' u hN w362383
  have w942729 : ∀ i : ℕ, i ≤ u.length → AlgebraicGeometry.Smooth (u.w011900 i ≫ q) :=
    fun i hi => w923143 u i hi
  have w846563 : ∀ i : ℕ, i < u.length →
      w700544 (w642662 (u.w058096 i) (u.center i)) := by
    intro i hi
    have := w942729 i hi.le
    exact ((w887372 (u.w058096 i ≫ (u.w011900 i ≫ q)) _).1
      (w371951 (u.w164846 i hi) (u.w836267 i hi))).1
  have w928715 : ∀ i : ℕ, (hi : i < u.length) →
      w227484 u hN i ≤ w565107 u i hi.le → w227484 u hN i ≤ u.center i := by
    intro i hi hM
    have := w942729 i hi.le
    refine w362383 i hi (w227484 u hN i) ?_
    have h1 : (((u.center i).support : Set ↥(u.v482225 i))) ⊆ w185976 (u.ideal i) μ :=
      u.w425098 i hi
    have h2 : (((w565107 u i hi.le).support : Set ↥(u.v482225 i))) = w185976 (u.ideal i) μ := by
      show (((w054139 k (u.w011900 i ≫ q) (u.ideal i) μ).support :
        Set ↥(u.v482225 i))) = _
      rw [w716219]
      exact w094262 k (u.w011900 i ≫ q) (u.ideal i) hμ
    have h3 : (((w565107 u i hi.le).support : Set ↥(u.v482225 i))) ⊆
        (((w227484 u hN i).support : Set ↥(u.v482225 i))) := by
      exact_mod_cast Scheme.IdealSheafData.support_antitone hM
    rw [h2] at h3
    exact fun x hx => h3 (h1 hx)
  have heq' : ∀ i : ℕ, i < u.length → w227484 u hN i ≤ u.center i →
      w642662 (u.w058096 i) (u.center i) * w227484 u hN (i + 1) =
        (w227484 u hN i).comap (u.w058096 i) := by
    intro i hi hb
    have hi' : i + 1 ≤ u.length := hi
    have : AlgebraicGeometry.IsLocallyNoetherian (u.v482225 (i + 1)) := hN (i + 1) hi'
    have hI : (w227484 u hN i).comap (u.w058096 i) ≤
        w642662 (u.w058096 i) (u.center i) ^ 1 :=
      w658949 (u.w058096 i) (w188408 hb)
    rw [pow_one] at hI
    have hc : w227484 u hN (i + 1) =
        @w552426 (u.v482225 (i + 1)) (hN (i + 1) hi')
          ((w227484 u hN i).comap (u.w058096 i))
          (w642662 (u.w058096 i) (u.center i)) := by
      rw [w234936, dif_pos hi']
    rw [hc]
    exact (w846563 i hi).w285657 hI
  have main : ∀ i : ℕ, (hi : i ≤ u.length) → w227484 u hN i ≤ w565107 u i hi := by
    intro i
    induction i with
    | zero =>
      intro hi
      have := w942729 0 hi
      have : AlgebraicGeometry.Smooth u.isoZero.hom := inferInstance
      have : AlgebraicGeometry.Smooth (u.isoZero.hom ≫ q) := inferInstance
      show w227484 u hN 0 ≤ w054139 k (u.w011900 0 ≫ q) (u.ideal 0) μ
      have e1 : w054139 k (u.w011900 0 ≫ q) (u.ideal 0) μ =
          w054139 k (u.isoZero.hom ≫ q) (A'.comap u.isoZero.hom) μ :=
        w976812 _ _ (by rw [w129261.w019596]) _ _ u.w263128 μ
      have e2 : w054139 k (u.isoZero.hom ≫ q) (A'.comap u.isoZero.hom) μ =
          (w054139 k q A' μ).comap u.isoZero.hom := by
        simp only [w716219]
        exact w042610 k q u.isoZero.hom (μ - 1) A'
      rw [e1, e2]
      exact le_rfl
    | succ j ih =>
      intro hj1
      have hj : j < u.length := hj1
      have w658672 := ih hj.le
      have hb := w928715 j hj w658672
      have hw : w227484 u hN (j + 1) = u.w392664 hN j hj (w227484 u hN j) hb :=
        w570236.w238555 u hN j hj (w227484 u hN j) hb
          (w227484 u hN (j + 1)) (heq' j hj hb)
      have := w942729 j hj.le
      have := w942729 (j + 1) hj1
      rw [hw]
      exact w570236.w633889 h u hμ hN j hj
        (w227484 u hN j) hb w658672
  exact ⟨w227484 u hN, rfl, fun i hi => heq' i hi (w928715 i hi (main i hi.le)),
    fun i hi => w928715 i hi (main i hi.le)⟩

end w947660

end
