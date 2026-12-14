import Mathlib
import R.M92452
import R.M61719
import R.M08729
import R.M88821
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

def w978480 {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u}) {X : Scheme.{u}}
    (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S) :
    X ⟶ AffineSpace n S :=
  AffineSpace.homOfVector (f ≫ AffineSpace n₁ S ↘ S)
    (fun i =>
      Sum.elim (fun a => f.appTop (AffineSpace.coord S a))
        (fun b => g.appTop (AffineSpace.coord S b)) (e.symm i))

@[simp]
theorem w753340 {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u})
    {X : Scheme.{u}} (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S) (a : n₁) :
    (w978480 e S f g).appTop (AffineSpace.coord S (e (Sum.inl a))) =
      f.appTop (AffineSpace.coord S a) := by
  simp [w978480]

@[simp]
theorem w902128 {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u})
    {X : Scheme.{u}} (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S) (b : n₂) :
    (w978480 e S f g).appTop (AffineSpace.coord S (e (Sum.inr b))) =
      g.appTop (AffineSpace.coord S b) := by
  simp [w978480]

theorem w465333 {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u})
    {X : Scheme.{u}} (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S) :
    w978480 e S f g ≫ AffineSpace n S ↘ S = f ≫ AffineSpace n₁ S ↘ S := by
  simp [w978480]

private theorem w272595 {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u})
    {X : Scheme.{u}} (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S) :
    w978480 e S f g ≫ AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a)) = f := by
  refine AffineSpace.hom_ext ?_ (fun a => ?_)
  · simp [w978480]
  · rw [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    simp

private theorem w341271 {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u})
    {X : Scheme.{u}} (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S)
    (hfg : f ≫ (AffineSpace n₁ S ↘ S) = g ≫ (AffineSpace n₂ S ↘ S)) :
    w978480 e S f g ≫ AffineSpace.reindex (S := S) (fun b : n₂ => e (Sum.inr b)) = g := by
  refine AffineSpace.hom_ext ?_ (fun b => ?_)
  · simpa [w978480] using hfg
  · rw [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    simp

private theorem w923124 {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u})
    {X : Scheme.{u}} (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S)
    (m : X ⟶ AffineSpace n S)
    (h₁ : m ≫ AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a)) = f)
    (h₂ : m ≫ AffineSpace.reindex (S := S) (fun b : n₂ => e (Sum.inr b)) = g) :
    m = w978480 e S f g := by
  refine AffineSpace.hom_ext ?_ (fun i => ?_)
  · have h : (m ≫ AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a))) ≫
        (AffineSpace n₁ S ↘ S) = f ≫ (AffineSpace n₁ S ↘ S) := by rw [h₁]
    simpa [w978480] using h
  · obtain ⟨j, rfl⟩ : ∃ j, e j = i := ⟨e.symm i, e.apply_symm_apply i⟩
    obtain (a | b) := j
    · have h : (m ≫ AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a))).appTop
          (AffineSpace.coord S a) = f.appTop (AffineSpace.coord S a) := by rw [h₁]
      rw [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h
      simpa using h
    · have h : (m ≫ AffineSpace.reindex (S := S) (fun b : n₂ => e (Sum.inr b))).appTop
          (AffineSpace.coord S b) = g.appTop (AffineSpace.coord S b) := by rw [h₂]
      rw [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h
      simpa using h

theorem w580400 {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u}) :
    IsPullback
      (AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a)))
      (AffineSpace.reindex (S := S) (fun b : n₂ => e (Sum.inr b)))
      (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) := by
  have hcomm : CommSq
      (AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a)))
      (AffineSpace.reindex (S := S) (fun b : n₂ => e (Sum.inr b)))
      (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) := ⟨by simp⟩
  have w500537 : Limits.pullback.fst (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) ≫
      (AffineSpace n₁ S ↘ S) =
      Limits.pullback.snd (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) ≫
      (AffineSpace n₂ S ↘ S) := Limits.pullback.condition
  have hA : w978480 e S
      (Limits.pullback.fst (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S))
      (Limits.pullback.snd (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S)) ≫
      AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a)) =
      Limits.pullback.fst (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) :=
    w272595 e S _ _
  have hB : w978480 e S
      (Limits.pullback.fst (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S))
      (Limits.pullback.snd (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S)) ≫
      AffineSpace.reindex (S := S) (fun b : n₂ => e (Sum.inr b)) =
      Limits.pullback.snd (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) :=
    w341271 e S _ _ w500537
  have w759487 : (𝟙 (AffineSpace n S)) = w978480 e S
      (AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a)))
      (AffineSpace.reindex (S := S) (fun b : n₂ => e (Sum.inr b))) :=
    w923124 e S _ _ _ (Category.id_comp _) (Category.id_comp _)
  refine IsPullback.of_iso_pullback hcomm
    { hom := Limits.pullback.lift _ _ hcomm.w
      inv := w978480 e S
        (Limits.pullback.fst (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S))
        (Limits.pullback.snd (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S))
      hom_inv_id := ?_
      inv_hom_id := ?_ }
    (Limits.pullback.lift_fst _ _ _) (Limits.pullback.lift_snd _ _ _)
  · rw [w759487]
    refine w923124 e S _ _ _ ?_ ?_
    · rw [Category.assoc, hA]
      exact Limits.pullback.lift_fst _ _ _
    · rw [Category.assoc, hB]
      exact Limits.pullback.lift_snd _ _ _
  · refine Limits.pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Limits.pullback.lift_fst, Category.id_comp]
      exact hA
    · rw [Category.assoc, Limits.pullback.lift_snd, Category.id_comp]
      exact hB

theorem w580015 (n₁ n₂ : Type u) (S : Scheme.{u}) :
    IsPullback
      (AffineSpace.reindex (S := S) (Sum.inl : n₁ → n₁ ⊕ n₂))
      (AffineSpace.reindex (S := S) (Sum.inr : n₂ → n₁ ⊕ n₂))
      (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) := by
  have h := w580400 (Equiv.refl (n₁ ⊕ n₂)) S
  exact h

def w393701 (n m : ℕ) :
    (ULift.{u} (Fin n) ⊕ ULift.{u} (Fin m)) ≃ ULift.{u} (Fin n ⊕ Fin m) where
  toFun := Sum.elim (fun a => ULift.up (Sum.inl a.down)) (fun b => ULift.up (Sum.inr b.down))
  invFun := fun i =>
    Sum.elim (fun a => Sum.inl (ULift.up a)) (fun b => Sum.inr (ULift.up b)) i.down
  left_inv := by rintro (⟨a⟩ | ⟨b⟩) <;> rfl
  right_inv := by rintro ⟨a | b⟩ <;> rfl

@[simp]
theorem w041017 (n m : ℕ) (a : Fin n) :
    w393701.{u} n m (Sum.inl (ULift.up a)) = ULift.up (Sum.inl a) := rfl

@[simp]
theorem w128853 (n m : ℕ) (b : Fin m) :
    w393701.{u} n m (Sum.inr (ULift.up b)) = ULift.up (Sum.inr b) := rfl

@[simp]
theorem w697272 (n m : ℕ) (a : Fin n) :
    (w393701.{u} n m).symm (ULift.up (Sum.inl a)) = Sum.inl (ULift.up a) := rfl

@[simp]
theorem w112516 (n m : ℕ) (b : Fin m) :
    (w393701.{u} n m).symm (ULift.up (Sum.inr b)) = Sum.inr (ULift.up b) := rfl

def w458970 (k : Type u) [Field k] (n m : ℕ) :
    w776099 k (ULift.{u} (Fin n ⊕ Fin m)) ⟶ w776099 k (ULift.{u} (Fin m)) :=
  AffineSpace.reindex (S := Spec (CommRingCat.of k))
    (fun j : ULift.{u} (Fin m) => (ULift.up (Sum.inr j.down) : ULift.{u} (Fin n ⊕ Fin m)))

def w211490 (k : Type u) [Field k] (n m : ℕ) :
    w776099 k (ULift.{u} (Fin n ⊕ Fin m)) ⟶ w776099 k (ULift.{u} (Fin n)) :=
  AffineSpace.reindex (S := Spec (CommRingCat.of k))
    (fun j : ULift.{u} (Fin n) => (ULift.up (Sum.inl j.down) : ULift.{u} (Fin n ⊕ Fin m)))

@[simp]
theorem w301104 (k : Type u) [Field k] (n m : ℕ) :
    w458970 k n m ≫ w643991 k (ULift.{u} (Fin m)) =
      w643991 k (ULift.{u} (Fin n ⊕ Fin m)) := by
  simp [w458970]

@[simp]
theorem w881114 (k : Type u) [Field k] (n m : ℕ) (j : Fin m) :
    (w458970 k n m).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) =
      AffineSpace.coord (Spec (CommRingCat.of k))
        (ULift.up (Sum.inr j) : ULift.{u} (Fin n ⊕ Fin m)) := by
  simp [w458970]

@[simp]
theorem w999847 (k : Type u) [Field k] (n m : ℕ) :
    w211490 k n m ≫ w643991 k (ULift.{u} (Fin n)) =
      w643991 k (ULift.{u} (Fin n ⊕ Fin m)) := by
  simp [w211490]

@[simp]
theorem w559452 (k : Type u) [Field k] (n m : ℕ) (j : Fin n) :
    (w211490 k n m).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) =
      AffineSpace.coord (Spec (CommRingCat.of k))
        (ULift.up (Sum.inl j) : ULift.{u} (Fin n ⊕ Fin m)) := by
  simp [w211490]

theorem w525690 (k : Type u) [Field k] (n m : ℕ) :
    IsPullback (w211490 k n m) (w458970 k n m)
      (w643991 k (ULift.{u} (Fin n)))
      (w643991 k (ULift.{u} (Fin m))) :=
  w580400 (w393701.{u} n m) (Spec (CommRingCat.of k))

theorem w463430 (hs : w650846.{u}) (k : Type u) [Field k] (n m : ℕ) :
    AlgebraicGeometry.Smooth (w458970 k n m) :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Smooth)
    (w525690 k n m) (hs k n)

theorem w918795 (hs : w650846.{u}) (k : Type u) [Field k] (n m : ℕ) :
    AlgebraicGeometry.Smooth (w211490 k n m) := by
  have w387345 : AlgebraicGeometry.Smooth (w643991 k (ULift.{u} (Fin m))) := hs k m
  have hpb : IsPullback (w211490 k n m) (w458970 k n m)
      (w643991 k (ULift.{u} (Fin n)))
      (w643991 k (ULift.{u} (Fin m))) :=
    w580400 (w393701.{u} n m) (Spec (CommRingCat.of k))
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb.flip w387345

theorem w881872 (hs : w650846.{u}) (k : Type u) [Field k]
    (n m : ℕ) :
    AlgebraicGeometry.Smooth (w643991 k (ULift.{u} (Fin n ⊕ Fin m))) := by
  have hn : AlgebraicGeometry.Smooth (w643991 k (ULift.{u} (Fin n))) := hs k n
  have hm : AlgebraicGeometry.Smooth (w643991 k (ULift.{u} (Fin m))) := hs k m
  have hbc : MorphismProperty.IsStableUnderBaseChange
      (@AlgebraicGeometry.Smooth : MorphismProperty Scheme.{u}) := inferInstance
  have hfst : AlgebraicGeometry.Smooth (w211490 k n m) :=
    hbc.of_isPullback (w525690 k n m).flip hm
  have hcomp : AlgebraicGeometry.Smooth
      (w211490 k n m ≫ w643991 k (ULift.{u} (Fin n))) :=
    MorphismProperty.comp_mem (@AlgebraicGeometry.Smooth : MorphismProperty Scheme.{u})
      _ _ hfst hn
  rwa [w999847] at hcomp

def w686238 (k : Type u) [Field k] (n m c : ℕ)
    (U : (w776099 k (ULift.{u} (Fin n))).Opens)
    (φ : U.toScheme ⟶ w776099 k (ULift.{u} (Fin c))) :
    (w211490 k n m ⁻¹ᵁ U).toScheme ⟶ w776099 k (ULift.{u} (Fin c ⊕ Fin m)) :=
  AffineSpace.homOfVector
    ((w211490 k n m ⁻¹ᵁ U).ι ≫ w643991 k (ULift.{u} (Fin n ⊕ Fin m)))
    (fun i =>
      Sum.elim
        (fun a : Fin c =>
          (AlgebraicGeometry.morphismRestrict (w211490 k n m) U ≫ φ).appTop
            (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up a)))
        (fun b : Fin m =>
          ((w211490 k n m ⁻¹ᵁ U).ι).appTop
            (AffineSpace.coord (Spec (CommRingCat.of k))
              (ULift.up (Sum.inr b) : ULift.{u} (Fin n ⊕ Fin m))))
        i.down)

theorem w842113 (k : Type u) [Field k] (n m c : ℕ)
    (U : (w776099 k (ULift.{u} (Fin n))).Opens)
    (φ : U.toScheme ⟶ w776099 k (ULift.{u} (Fin c))) :
    w686238 k n m c U φ ≫ w643991 k (ULift.{u} (Fin c ⊕ Fin m)) =
      (w211490 k n m ⁻¹ᵁ U).ι ≫ w643991 k (ULift.{u} (Fin n ⊕ Fin m)) := by
  simp [w686238]

theorem w507323 (k : Type u) [Field k] (n m c : ℕ)
    (U : (w776099 k (ULift.{u} (Fin n))).Opens)
    (φ : U.toScheme ⟶ w776099 k (ULift.{u} (Fin c))) :
    w686238 k n m c U φ ≫ w458970 k c m =
      (w211490 k n m ⁻¹ᵁ U).ι ≫ w458970 k n m := by
  refine AffineSpace.hom_ext ?_ ?_
  · rw [Category.assoc, w301104, Category.assoc, w301104, w842113]
  · rintro ⟨j⟩
    simp only [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    rw [w881114, w881114]
    simp [w686238]

theorem w972532 (k : Type u) [Field k] (n m c : ℕ)
    (U : (w776099 k (ULift.{u} (Fin n))).Opens)
    (φ : U.toScheme ⟶ w776099 k (ULift.{u} (Fin c)))
    (hφ : φ ≫ w643991 k (ULift.{u} (Fin c)) =
      U.ι ≫ w643991 k (ULift.{u} (Fin n))) :
    AlgebraicGeometry.morphismRestrict (w211490 k n m) U ≫ φ =
      w686238 k n m c U φ ≫ w211490 k c m := by
  refine AffineSpace.hom_ext ?_ ?_
  · have h1 : (AlgebraicGeometry.morphismRestrict (w211490 k n m) U ≫ φ) ≫
        w643991 k (ULift.{u} (Fin c)) =
        (w211490 k n m ⁻¹ᵁ U).ι ≫ w643991 k (ULift.{u} (Fin n ⊕ Fin m)) := by
      rw [Category.assoc, hφ, morphismRestrict_ι_assoc, w999847]
    have h2 : (w686238 k n m c U φ ≫ w211490 k c m) ≫
        w643991 k (ULift.{u} (Fin c)) =
        (w211490 k n m ⁻¹ᵁ U).ι ≫ w643991 k (ULift.{u} (Fin n ⊕ Fin m)) := by
      rw [Category.assoc, w999847, w842113]
    exact h1.trans h2.symm
  · rintro ⟨j⟩
    have h : (w686238 k n m c U φ ≫ w211490 k c m).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) =
        (AlgebraicGeometry.morphismRestrict (w211490 k n m) U ≫ φ).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) := by
      rw [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.comp_apply, w559452]
      simp [w686238]
    exact h.symm

theorem w057448 (k : Type u) [Field k] (n m c : ℕ)
    (U : (w776099 k (ULift.{u} (Fin n))).Opens)
    (φ : U.toScheme ⟶ w776099 k (ULift.{u} (Fin c)))
    (hφ : φ ≫ w643991 k (ULift.{u} (Fin c)) =
      U.ι ≫ w643991 k (ULift.{u} (Fin n))) :
    IsPullback (w686238 k n m c U φ)
      (AlgebraicGeometry.morphismRestrict (w211490 k n m) U)
      (w211490 k c m) φ := by
  have w896916 : IsPullback (AlgebraicGeometry.morphismRestrict (w211490 k n m) U)
      (w211490 k n m ⁻¹ᵁ U).ι U.ι (w211490 k n m) :=
    AlgebraicGeometry.isPullback_morphismRestrict (w211490 k n m) U
  have w254445 := w896916.paste_vert (w525690 k n m)
  have w493664 : IsPullback (AlgebraicGeometry.morphismRestrict (w211490 k n m) U)
      (w686238 k n m c U φ ≫ w458970 k c m)
      (φ ≫ w643991 k (ULift.{u} (Fin c)))
      (w643991 k (ULift.{u} (Fin m))) := by
    rw [w507323, hφ]
    exact w254445
  exact (w493664.of_bot (w972532 k n m c U φ hφ)
    (w525690 k c m)).flip

theorem w850167 (_hs : w650846.{u}) (k : Type u) [Field k] (n m c : ℕ)
    (U : (w776099 k (ULift.{u} (Fin n))).Opens)
    (φ : U.toScheme ⟶ w776099 k (ULift.{u} (Fin c)))
    [AlgebraicGeometry.Smooth φ]
    (hφ : φ ≫ w643991 k (ULift.{u} (Fin c)) =
      U.ι ≫ w643991 k (ULift.{u} (Fin n))) :
    AlgebraicGeometry.Smooth (w686238 k n m c U φ) := by
  have hsmooth : AlgebraicGeometry.Smooth φ := ‹AlgebraicGeometry.Smooth φ›
  exact MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Smooth)
    (w057448 k n m c U φ hφ).flip hsmooth

end w947660

end
