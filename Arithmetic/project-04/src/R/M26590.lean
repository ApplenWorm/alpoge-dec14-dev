import Mathlib
import R.M70167
import R.M74618
import R.M17658

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace w947660

theorem w270770 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) :
    U ≤ p ⁻¹ᵁ ⊤ := by
  intro _ _
  trivial

noncomputable def w966520 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) : k →+* Γ(X, U) :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appLE ⊤ U (w270770 k p U)).hom

theorem w050466 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) :
    w966520 k p U =
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appLE ⊤ U (w270770 k p U)).hom :=
  rfl

theorem w482687 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) {U V : X.Opens} (h : V ≤ U) :
    (X.presheaf.map (homOfLE h).op).hom.comp (w966520 k p U) =
      w966520 k p V := by
  have key : ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appLE ⊤ U (w270770 k p U)) ≫
      X.presheaf.map (homOfLE h).op =
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appLE ⊤ V (w270770 k p V) := by
    rw [Category.assoc, Scheme.Hom.appLE_map]
  rw [w050466 k p U, w050466 k p V, ← CommRingCat.hom_comp, key]

theorem w397973 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) {U V : X.Opens} (h : V ≤ U) (a : k) :
    (X.presheaf.map (homOfLE h).op).hom (w966520 k p U a) =
      w966520 k p V a :=
  DFunLike.congr_fun (w482687 k p h) a

@[reducible] noncomputable def w574930 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) : Algebra k Γ(X, U) :=
  (w966520 k p U).toAlgebra

theorem w689981 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) :
    @algebraMap k Γ(X, U) _ _ (w574930 k p U) = w966520 k p U :=
  rfl

theorem w691519 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) (f : Γ(X, U))
    [Algebra k Γ(X, U)] [Algebra k Γ(X, X.basicOpen f)]
    [Algebra Γ(X, U) Γ(X, X.basicOpen f)]
    (hU : algebraMap k Γ(X, U) = w966520 k p U)
    (hV : algebraMap k Γ(X, X.basicOpen f) = w966520 k p (X.basicOpen f))
    (hres : algebraMap Γ(X, U) Γ(X, X.basicOpen f) =
      (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom) :
    IsScalarTower k Γ(X, U) Γ(X, X.basicOpen f) :=
  IsScalarTower.of_algebraMap_eq fun x => by
    rw [hV, hres, hU, w397973]

theorem w412923 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (U : X.affineOpens)
    [Algebra k Γ(X, U.1)] (h : algebraMap k Γ(X, U.1) = w966520 k p U.1) :
    Algebra.FiniteType k Γ(X, U.1) := by
  have hft : (p.appLE ⊤ U.1 (w270770 k p U.1)).hom.FiniteType := by
    apply Scheme.Hom.finiteType_appLE p (isAffineOpen_top _) U.2
  have hcomp : (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom = RingHom.id _ := by
    rw [← CommRingCat.hom_comp, Iso.hom_inv_id, CommRingCat.hom_id]
  have hsurj : Function.Surjective ⇑(Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom := fun y =>
    ⟨(Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom y, DFunLike.congr_fun hcomp y⟩
  have hiso : (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom.FiniteType :=
    RingHom.FiniteType.of_surjective _ hsurj
  have hst : (w966520 k p U.1).FiniteType := by
    rw [w050466, CommRingCat.hom_comp]
    exact hft.comp hiso
  have hinst : ‹Algebra k Γ(X, U.1)› = (w966520 k p U.1).toAlgebra :=
    Algebra.algebra_ext _ _ fun r => DFunLike.congr_fun h r
  rw [hinst]
  exact hst

theorem w411460 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (U : X.affineOpens)
    [Algebra k Γ(X, U.1)] (h : algebraMap k Γ(X, U.1) = w966520 k p U.1) :
    IsNoetherianRing Γ(X, U.1) := by
  have : Algebra.FiniteType k Γ(X, U.1) := w412923 k p U h
  exact Algebra.FiniteType.isNoetherianRing k Γ(X, U.1)

theorem w595783 (k : Type u) [CommRing k]
    [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] (U : X.affineOpens) [Algebra k Γ(X, U.1)]
    (h : algebraMap k Γ(X, U.1) = w966520 k p U.1) :
    Module.FinitePresentation Γ(X, U.1) (KaehlerDifferential k Γ(X, U.1)) := by
  have : Algebra.FiniteType k Γ(X, U.1) := w412923 k p U h
  have : IsNoetherianRing Γ(X, U.1) := w411460 k p U h
  have : Module.Finite Γ(X, U.1) (KaehlerDifferential k Γ(X, U.1)) := inferInstance
  exact Module.finitePresentation_of_finite ..

private theorem w758044 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) :
    ∀ (U : X.affineOpens) (f : Γ(X, U.1)),
      Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
          (@w516337 k _ _ _ (w574930 k p U.1) (I.ideal U)) =
        @w516337 k _ _ _ (w574930 k p (X.affineBasicOpen f).1)
          (I.ideal (X.affineBasicOpen f)) := by
  intro U f
  let w146699 : Algebra k Γ(X, U.1) := w574930 k p U.1
  let w991407 : Algebra k Γ(X, X.basicOpen f) := w574930 k p (X.basicOpen f)
  let w572521 : Algebra Γ(X, U.1) Γ(X, X.basicOpen f) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom.toAlgebra
  have w125541 : IsScalarTower k Γ(X, U.1) Γ(X, X.basicOpen f) :=
    w691519 k p U.1 f rfl rfl rfl
  have hloc : IsLocalization.Away f Γ(X, X.basicOpen f) := U.2.isLocalization_basicOpen f
  have hfp : Module.FinitePresentation Γ(X, U.1) (KaehlerDifferential k Γ(X, U.1)) :=
    w595783 k p U rfl
  have hI : Ideal.map (algebraMap Γ(X, U.1) Γ(X, X.basicOpen f)) (I.ideal U) =
      I.ideal (X.affineBasicOpen f) := I.map_ideal_basicOpen U f
  have key := w429313 (k := k) (S' := Γ(X, X.basicOpen f)) f (I.ideal U)
  exact key.trans (congrArg (@w516337 k _ Γ(X, X.basicOpen f) _ w991407) hI)

noncomputable def w589244 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData) :
    X.IdealSheafData where
  ideal U := @w516337 k _ _ _ (w574930 k p U.1) (I.ideal U)
  map_ideal_basicOpen := w758044 k p I

@[simp] theorem w281606 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (U : X.affineOpens) :
    (w589244 k p I).ideal U = @w516337 k _ _ _ (w574930 k p U.1) (I.ideal U) :=
  rfl

theorem w932152 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData) :
    I ≤ w589244 k p I := by
  have h : ∀ U : X.affineOpens, I.ideal U ≤ (w589244 k p I).ideal U := by
    intro U
    exact @w359464 k _ _ _ (w574930 k p U.1) (I.ideal U)
  exact h

theorem w629314 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] :
    Monotone (w589244 k p) := by
  intro I J h
  have key : ∀ U : X.affineOpens,
      (w589244 k p I).ideal U ≤ (w589244 k p J).ideal U := by
    intro U
    have hU : I.ideal U ≤ J.ideal U := h U
    rw [w281606, w281606]
    exact @w338161 k _ _ _ (w574930 k p U.1) _ _ hU
  exact key

theorem w031156 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I J : X.IdealSheafData) :
    w589244 k p (I * J) ≤ I * w589244 k p J ⊔ J * w589244 k p I := by
  have h : ∀ U : X.affineOpens,
      (w589244 k p (I * J)).ideal U ≤
        (I * w589244 k p J ⊔ J * w589244 k p I).ideal U := by
    intro U
    have hmul : ∀ A B : X.IdealSheafData, (A * B).ideal U = A.ideal U * B.ideal U := by
      intro A B
      simp [Scheme.IdealSheafData.ideal_mul]
    have key := @w901210 k _ Γ(X, U.1) _ (w574930 k p U.1)
      (I.ideal U) (J.ideal U)
    have h1 : (w589244 k p (I * J)).ideal U =
        @w516337 k _ _ _ (w574930 k p U.1) (I.ideal U * J.ideal U) := by
      rw [w281606, hmul]
    have h2 : @w516337 k _ _ _ (w574930 k p U.1) (I.ideal U) =
        (w589244 k p I).ideal U := (w281606 k p I U).symm
    have h3 : @w516337 k _ _ _ (w574930 k p U.1) (J.ideal U) =
        (w589244 k p J).ideal U := (w281606 k p J U).symm
    rw [h1]
    refine key.trans (sup_le ?_ ?_)
    · rw [h3, ← hmul]
      exact Scheme.IdealSheafData.le_def.mp le_sup_left U
    · rw [h2, ← hmul]
      exact Scheme.IdealSheafData.le_def.mp le_sup_right U
  exact h

theorem w537182 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData) (n : ℕ) :
    w589244 k p (I ^ (n + 1)) ≤ I ^ n * w589244 k p I := by
  have key : ∀ U : X.affineOpens,
      (w589244 k p (I ^ (n + 1))).ideal U ≤ (I ^ n * w589244 k p I).ideal U := by
    intro U
    have hmul : ∀ A B : X.IdealSheafData, (A * B).ideal U = A.ideal U * B.ideal U := by
      intro A B
      simp [Scheme.IdealSheafData.ideal_mul]
    have w462571 : ∀ m : ℕ, (I ^ m).ideal U = I.ideal U ^ m := fun m =>
      congrFun (Scheme.IdealSheafData.ideal_pow I m) U
    rw [hmul, w281606, w281606, w462571, w462571]
    exact @w690889 k _ _ _ (w574930 k p U.1) (I.ideal U) n
  exact key

noncomputable def w636749 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] :
    ℕ → X.IdealSheafData → X.IdealSheafData
  | 0, I => I
  | (r + 1), I => w589244 k p (w636749 k p r I)

@[simp] theorem w022924 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) : w636749 k p 0 I = I :=
  rfl

theorem w354027 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (r : ℕ) (I : X.IdealSheafData) :
    w636749 k p (r + 1) I = w589244 k p (w636749 k p r I) :=
  rfl

theorem w129169 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData) :
    w636749 k p 1 I = w589244 k p I :=
  rfl

theorem w608457 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (r s : ℕ) (I : X.IdealSheafData) :
    w636749 k p (r + s) I =
      w636749 k p r (w636749 k p s I) := by
  induction r with
  | zero => rw [Nat.zero_add, w022924]
  | succ n ih =>
      rw [add_right_comm, w354027, w354027, ih]

@[simp] theorem w573642 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (r : ℕ)
    (I : X.IdealSheafData) (U : X.affineOpens) :
    (w636749 k p r I).ideal U =
      @w307510 k _ _ _ (w574930 k p U.1) r (I.ideal U) := by
  induction r with
  | zero =>
      rw [w022924,
        @w677239 k _ _ _ (w574930 k p U.1) (I.ideal U)]
  | succ n ih =>
      rw [w354027, w281606, ih,
        @w280806 k _ _ _ (w574930 k p U.1) n (I.ideal U)]

theorem w459735 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (r : ℕ) (I : X.IdealSheafData) :
    I ≤ w636749 k p r I := by
  induction r with
  | zero => exact le_rfl
  | succ n ih =>
    rw [w354027]
    exact le_trans ih (w932152 k p (w636749 k p n I))

theorem w909625 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (r : ℕ) :
    Monotone (w636749 k p r) := by
  induction r with
  | zero =>
    intro I J h
    exact h
  | succ n ih =>
    intro I J h
    rw [w354027, w354027]
    exact w629314 k p (ih h)

end w947660
