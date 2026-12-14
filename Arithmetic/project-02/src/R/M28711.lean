import Mathlib
import R.M20593
import R.M92452
import R.M94334
import R.M66304
import R.M53536
import R.M00076
import R.M68617
import R.M86160
import R.M88175
import R.M97060
import R.M26590
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

namespace w248731

variable {X X₁ : Scheme.{u}} {k : Type u} [Field k]
  {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {U : X.Opens} {m : ℕ}
  {c : w624375 p U m} {S : Finset (Fin m)} {s : Fin m}

private theorem w949196 {R₁ R₂ R₃ : CommRingCat.{u}} (a : R₁ ⟶ R₂)
    (b : R₂ ⟶ R₃) (x : R₁) : (a ≫ b).hom x = b.hom (a.hom x) := rfl

private theorem w711238 {A B C : Scheme.{u}} (φ : A ⟶ B) (ψ : B ⟶ C)
    (t : Γ(C, ⊤)) :
    ((φ ≫ ψ).appTop).hom t = (φ.appTop).hom ((ψ.appTop).hom t) := rfl

private theorem w182212 {T : Type u} [TopologicalSpace T]
    (F : (TopologicalSpace.Opens T)ᵒᵖ ⥤ CommRingCat.{u})
    {A B : (TopologicalSpace.Opens T)ᵒᵖ} (α β : A ⟶ B) : F.map α = F.map β := by
  rw [Quiver.Hom.unop_inj (Subsingleton.elim α.unop β.unop)]

private theorem w505823 {T : Type u} [TopologicalSpace T]
    (F : (TopologicalSpace.Opens T)ᵒᵖ ⥤ CommRingCat.{u})
    {A B C : (TopologicalSpace.Opens T)ᵒᵖ} (a : A ⟶ B) (b : B ⟶ C) (c : A ⟶ C) :
    F.map a ≫ F.map b = F.map c := by
  rw [← F.map_comp]
  exact w182212 F _ c

private theorem w989533 {Y : Scheme.{u}} (W : Y.Opens) :
    (⊤ : W.toScheme.Opens) ≤ W.ι ⁻¹ᵁ W := by
  intro x _
  exact x.2

private theorem w209295 {Y Y₁ : Scheme.{u}} (g : Y₁ ⟶ Y) :
    (⊤ : Y₁.Opens) ≤ g ⁻¹ᵁ (⊤ : Y.Opens) := by
  simp

private theorem w534327 {Y : Scheme.{u}} (W : Y.Opens) :
    W.topIso.inv = W.ι.appLE W ⊤ (w989533 W) := by
  simp [Scheme.Hom.appLE]
  exact (w505823 Y.presheaf _ _ _).symm

private theorem w340025 {Y Y₁ : Scheme.{u}} (g₁ g₂ : Y₁ ⟶ Y) (h : g₁ = g₂)
    (W : Y.Opens) (V : Y₁.Opens) (e₁ : V ≤ g₁ ⁻¹ᵁ W) (e₂ : V ≤ g₂ ⁻¹ᵁ W) :
    g₁.appLE W V e₁ = g₂.appLE W V e₂ := by
  subst h
  rfl

private theorem w218441 {Y Y₁ : Scheme.{u}} (f : Y₁ ⟶ Y)
    (W : Y.Opens) (V : Y₁.Opens) (hV : V ≤ f ⁻¹ᵁ W) :
    f.appLE W V hV ≫ V.topIso.inv = W.topIso.inv ≫ (f.resLE W V hV).appTop := by
  have happ : (f.resLE W V hV).appTop
      = (f.resLE W V hV).appLE ⊤ ⊤ (w209295 (f.resLE W V hV)) :=
    (Scheme.Hom.appLE_eq_app (f.resLE W V hV)).symm
  rw [w534327, w534327, happ,
    Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  exact w340025 (V.ι ≫ f) (f.resLE W V hV ≫ W.ι) (by simp) W ⊤ _ _

private theorem w121480 {Y Y₁ : Scheme.{u}} (f : Y₁ ⟶ Y)
    (W : Y.Opens) (V : Y₁.Opens) (hV : V ≤ f ⁻¹ᵁ W) :
    W.topIso.hom ≫ f.appLE W V hV = (f.resLE W V hV).appTop ≫ V.topIso.hom := by
  have h := w218441 f W V hV
  calc W.topIso.hom ≫ f.appLE W V hV
      = W.topIso.hom ≫ (f.appLE W V hV ≫ V.topIso.inv) ≫ V.topIso.hom := by
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = W.topIso.hom ≫ (W.topIso.inv ≫ (f.resLE W V hV).appTop) ≫ V.topIso.hom := by rw [h]
    _ = (f.resLE W V hV).appTop ≫ V.topIso.hom := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]

private theorem w656294 {Y Y₁ : Scheme.{u}} (f : Y₁ ⟶ Y)
    (W : Y.Opens) (V : Y₁.Opens) (hV : V ≤ f ⁻¹ᵁ W) (y : Γ(W.toScheme, ⊤)) :
    (f.appLE W V hV).hom (W.topIso.hom.hom y)
      = V.topIso.hom.hom ((f.resLE W V hV).appTop.hom y) := by
  have h2 : (W.topIso.hom ≫ f.appLE W V hV).hom y
      = ((f.resLE W V hV).appTop ≫ V.topIso.hom).hom y := by
    rw [w121480 f W V hV]
  rw [w949196, w949196] at h2
  exact h2

private theorem w925340 {Y Y₁ : Scheme.{u}} (f : Y₁ ⟶ Y) (W : Y.Opens)
    (V : Y₁.Opens) (hV : V ≤ f ⁻¹ᵁ W) (a : Γ(Y, W)) :
    V.topIso.inv.hom ((f.appLE W V hV).hom a)
      = ((f.resLE W V hV).appTop).hom (W.topIso.inv.hom a) := by
  have h := w218441 f W V hV
  have h2 := congrArg (fun φ : Γ(Y, W) ⟶ Γ(V.toScheme, ⊤) => CommRingCat.Hom.hom φ a) h
  rw [w949196, w949196] at h2
  exact h2

theorem w581809 (B : w248731 π c S s) (D : X.IdealSheafData) :
    w360251 (D.comap π) B.domain =
      (w360251 D U).comap (π.resLE U B.domain B.w806573) := by
  rw [w830706, w830706,
    ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    AlgebraicGeometry.Scheme.Hom.resLE_comp_ι]

theorem w040769 (B : w248731 π c S s)
    (Z : X.IdealSheafData) (hs : s ∈ S) (w512847 : w360251 Z U = c.w230504 S) :
    w360251 (w642662 π Z) B.domain = B.w667821.w230504 {s} := by
  have h1 := w581809 B Z
  rw [w319826, h1, w512847]
  exact w044804 c B.w667821 (π.resLE U B.domain B.w806573) B.comm hs

theorem w655632 (B : w248731 π c S s)
    (D : X.IdealSheafData) (j : Fin m) (hj : j ∈ S) (hjs : j ≠ s)
    (hD : w360251 D U = c.w230504 {j}) :
    w360251 (D.comap π) B.domain =
      B.w667821.w230504 {j} * B.w667821.w230504 {s} := by
  rw [w581809 B D, hD]
  exact w503286 c B.w667821
    (π.resLE U B.domain B.w806573) B.comm j hj hjs

theorem w931822 (B : w248731 π c S s)
    (D : X.IdealSheafData) (hD : w360251 D U = c.w230504 {s}) :
    w360251 (D.comap π) B.domain = B.w667821.w230504 {s} := by
  rw [w581809 B D, hD]
  exact w677896 c B.w667821
    (π.resLE U B.domain B.w806573) B.comm

theorem w558462 (B : w248731 π c S s)
    (D : X.IdealSheafData) (j : Fin m) (hj : j ∉ S)
    (hD : w360251 D U = c.w230504 {j}) :
    w360251 (D.comap π) B.domain = B.w667821.w230504 {j} := by
  rw [w581809 B D, hD]
  exact w388722 c B.w667821
    (π.resLE U B.domain B.w806573) B.comm j hj

theorem w898461 (B : w248731 π c S s)
    (D : X.IdealSheafData) (hD : w360251 D U = ⊤) :
    w360251 (D.comap π) B.domain = ⊤ := by
  rw [w581809 B D, hD, Scheme.IdealSheafData.comap_top]

theorem w198486 (B : w248731 π c S s) (i : Fin m)
    (hi : i ∈ S) (his : i ≠ s) :
    (π.appLE U B.domain B.w806573).hom (c.v724479 i) =
      B.w667821.v724479 i * B.w667821.v724479 s := by
  have h0 : ((B.w667821.map ≫ w679471 k m S s).appTop).hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i : ULift.{u} (Fin m)))
      = ((π.resLE U B.domain B.w806573 ≫ c.map).appTop).hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i : ULift.{u} (Fin m))) :=
    congrArg (fun φ : B.domain.toScheme ⟶ w517865 k m =>
      (φ.appTop).hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i : ULift.{u} (Fin m)))) B.comm
  rw [w711238, w711238,
    w990975 k m S s i hi his, map_mul] at h0
  have w036682 := h0.symm
  rw [w624375.w581783 c i, w624375.w581783 B.w667821 i, w624375.w581783 B.w667821 s,
    w656294 π U B.domain B.w806573, w036682, map_mul]

theorem w724764 (B : w248731 π c S s) :
    (π.appLE U B.domain B.w806573).hom (c.v724479 s) = B.w667821.v724479 s := by
  have h1 : (w679471 k m S s).appTop ≫ B.w667821.map.appTop
      = c.map.appTop ≫ (π.resLE U B.domain B.w806573).appTop := by
    refine CommRingCat.hom_ext (RingHom.ext fun z => ?_)
    exact congrArg (fun φ : B.domain.toScheme ⟶ w517865 k m => (φ.appTop).hom z) B.comm
  have h2 : B.w667821.map.appTop.hom
        ((w679471 k m S s).appTop.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s : ULift.{u} (Fin m))))
      = (π.resLE U B.domain B.w806573).appTop.hom
          (c.map.appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s : ULift.{u} (Fin m)))) := by
    have h3 : ((w679471 k m S s).appTop ≫ B.w667821.map.appTop).hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s : ULift.{u} (Fin m)))
        = (c.map.appTop ≫ (π.resLE U B.domain B.w806573).appTop).hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s : ULift.{u} (Fin m))) := by
      rw [h1]
    exact h3
  rw [w488047] at h2
  rw [w624375.w581783 c s, w624375.w581783 B.w667821 s, h2]
  exact w656294 π U B.domain B.w806573 _

theorem w646036 (B : w248731 π c S s) (i : Fin m) (hi : i ∉ S) :
    (π.appLE U B.domain B.w806573).hom (c.v724479 i) = B.w667821.v724479 i := by
  have hcomm : (w679471 k m S s).appTop ≫ (B.w667821.map).appTop
      = (c.map).appTop ≫ (π.resLE U B.domain B.w806573).appTop := by
    refine CommRingCat.hom_ext (RingHom.ext fun z => ?_)
    exact congrArg (fun φ : B.domain.toScheme ⟶ w517865 k m => (φ.appTop).hom z) B.comm
  have hx : (B.w667821.map).appTop.hom
        ((w679471 k m S s).appTop.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i : ULift.{u} (Fin m))))
      = (π.resLE U B.domain B.w806573).appTop.hom
        ((c.map).appTop.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i : ULift.{u} (Fin m)))) := by
    have h2 : ((w679471 k m S s).appTop ≫ (B.w667821.map).appTop).hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i : ULift.{u} (Fin m)))
        = ((c.map).appTop ≫ (π.resLE U B.domain B.w806573).appTop).hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i : ULift.{u} (Fin m))) := by
      rw [hcomm]
    rw [w949196, w949196] at h2
    exact h2
  rw [w503763 k m S s i hi] at hx
  simp only [w624375.w581783]
  rw [hx]
  exact w656294 π U B.domain B.w806573 _

theorem w835089 (B : w248731 π c S s) (i : Fin m) :
    (π.appLE U B.domain B.w806573).hom (c.v724479 i) =
      if i ∈ S ∧ i ≠ s then B.w667821.v724479 i * B.w667821.v724479 s else B.w667821.v724479 i := by
  by_cases h : i ∈ S ∧ i ≠ s
  · rw [if_pos h]
    exact B.w198486 i h.1 h.2
  · rw [if_neg h]
    by_cases hi : i ∈ S
    · have w919002 : i = s := by
        by_contra w713276
        exact h ⟨hi, w713276⟩
      rw [w919002]
      exact B.w724764
    · exact B.w646036 i hi

theorem w931715 (B : w248731 π c S s) (i : Fin m) :
    (π.appLE U B.domain B.w806573).hom
        (c.w501774 (MvPolynomial.X (ULift.up i : ULift.{u} (Fin m)))) =
      if i ∈ S ∧ i ≠ s then B.w667821.v724479 i * B.w667821.v724479 s else B.w667821.v724479 i := by
  rw [w624375.w162317]
  exact B.w835089 i

def w026246 (B : w248731 π c S s) :
    MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) →+* Γ(X₁, B.domain) :=
  MvPolynomial.eval₂Hom (π.appLE U B.domain B.w806573).hom
    (fun i : ULift.{u} (Fin m) => B.w667821.v724479 i.down)

theorem w328153 (B : w248731 π c S s) :
    B.w026246 = MvPolynomial.eval₂Hom (π.appLE U B.domain B.w806573).hom
      (fun i : ULift.{u} (Fin m) => B.w667821.v724479 i.down) := rfl

theorem w963233 (B : w248731 π c S s) (a : Γ(X, U)) :
    B.w026246 (MvPolynomial.C a) = (π.appLE U B.domain B.w806573).hom a := by
  simp [w026246]

theorem w817804 (B : w248731 π c S s) (i : Fin m) :
    B.w026246 (MvPolynomial.X (ULift.up i : ULift.{u} (Fin m))) = B.w667821.v724479 i := by
  simp [w026246]

def w936884 (_B : w248731 π c S s) (i : Fin m) :
    MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) :=
  (if i ∈ S ∧ i ≠ s then
      MvPolynomial.X (ULift.up i : ULift.{u} (Fin m)) *
        MvPolynomial.X (ULift.up s : ULift.{u} (Fin m))
    else MvPolynomial.X (ULift.up i : ULift.{u} (Fin m))) - MvPolynomial.C (c.v724479 i)

theorem w104950 (B : w248731 π c S s) (i : Fin m) :
    B.w936884 i =
      (if i ∈ S ∧ i ≠ s then
          MvPolynomial.X (ULift.up i : ULift.{u} (Fin m)) *
            MvPolynomial.X (ULift.up s : ULift.{u} (Fin m))
        else MvPolynomial.X (ULift.up i : ULift.{u} (Fin m))) -
        MvPolynomial.C (c.v724479 i) := rfl

theorem w392305 (B : w248731 π c S s) (i : Fin m) :
    B.w026246 (B.w936884 i) = 0 := by
  rw [w104950]
  by_cases h : i ∈ S ∧ i ≠ s
  · rw [if_pos h, map_sub, map_mul, w817804, w817804, w963233, B.w835089 i,
      if_pos h, sub_self]
  · rw [if_neg h, map_sub, w817804, w963233, B.w835089 i, if_neg h, sub_self]

theorem w537686 (B : w248731 π c S s)
    (a : MvPolynomial (ULift.{u} (Fin m)) Γ(X, U))
    (ha : a ∈ Ideal.span (Set.range B.w936884)) : B.w026246 a = 0 := by
  have h : Ideal.span (Set.range B.w936884) ≤ RingHom.ker B.w026246 := by
    rw [Ideal.span_le]
    rintro x ⟨i, rfl⟩
    exact RingHom.mem_ker.mpr (B.w392305 i)
  exact RingHom.mem_ker.mp (h ha)

def w006844 (B : w248731 π c S s) :
    (MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) ⧸ Ideal.span (Set.range B.w936884)) →+*
      Γ(X₁, B.domain) :=
  Ideal.Quotient.lift (Ideal.span (Set.range B.w936884)) B.w026246
    B.w537686

theorem w701206 (B : w248731 π c S s)
    (a : MvPolynomial (ULift.{u} (Fin m)) Γ(X, U)) :
    B.w006844 (Ideal.Quotient.mk (Ideal.span (Set.range B.w936884)) a) = B.w026246 a := rfl

private theorem w908386 {R T : CommRingCat.{u}} (e : R ≅ T) (x : R) :
    e.inv.hom (e.hom.hom x) = x := by
  have h := congrArg (fun φ : R ⟶ R => CommRingCat.Hom.hom φ x) e.hom_inv_id
  simpa only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, CommRingCat.hom_id,
    RingHom.id_apply] using h

private theorem w275509 {R T : CommRingCat.{u}} (e : R ≅ T) (x : T) :
    e.hom.hom (e.inv.hom x) = x := by
  have h := congrArg (fun φ : T ⟶ T => CommRingCat.Hom.hom φ x) e.inv_hom_id
  simpa only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, CommRingCat.hom_id,
    RingHom.id_apply] using h

private def w299622 (k : Type u) [Field k] (m : ℕ) :
    CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k) ≅ Γ(w517865 k m, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).symm ≪≫
    Scheme.Γ.mapIso (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).op

private theorem w137379 (k : Type u) [Field k] (m : ℕ)
    (x : MvPolynomial (ULift.{u} (Fin m)) k) :
    (w299622 k m).hom.hom x = w253563 k m x := rfl

private theorem w540221 (k : Type u) [Field k] (m : ℕ)
    (i : ULift.{u} (Fin m)) :
    (w299622 k m).hom.hom (MvPolynomial.X i)
      = AffineSpace.coord (Spec (CommRingCat.of k)) i := by
  have w651705 : ∀ x : Γ(w517865 k m, ⊤),
      ((AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop).hom
        (((AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).inv.appTop).hom x) = x := by
    intro x
    exact w275509
      (Scheme.Γ.mapIso (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).op) x
  have h := AffineSpace.SpecIso_inv_appTop_coord (CommRingCat.of k) i
  have h2 : (w299622 k m).hom.hom (MvPolynomial.X i)
      = ((AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop).hom
        (((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv).hom
          (MvPolynomial.X i)) := rfl
  rw [h2, ← h, w651705]

private theorem w699542 (k : Type u) [Field k] (m : ℕ) :
    (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom ≫
        Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k)) =
      w382548 k m := by
  have h : (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).inv ≫
      w382548 k m =
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k)) := by
    simp
  rw [← h, Iso.hom_inv_id_assoc]

private theorem w939687 (k : Type u) [Field k] (m : ℕ) (a : k) :
    (w299622 k m).hom.hom (MvPolynomial.C a)
      = ((w382548 k m).appTop).hom
        (((Scheme.ΓSpecIso (CommRingCat.of k)).inv).hom a) := by
  have h0 : (Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k))).appTop ≫
      (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop
      = (w382548 k m).appTop := by
    refine CommRingCat.hom_ext (RingHom.ext fun z => ?_)
    exact congrArg (fun φ : w517865 k m ⟶ Spec (CommRingCat.of k) =>
      (φ.appTop).hom z) (w699542 k m)
  have key : (CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k)) ≫
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv ≫
        (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop
      = (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (w382548 k m).appTop := by
    rw [← Category.assoc, Scheme.ΓSpecIso_inv_naturality, Category.assoc, h0]
  have e1 : (w299622 k m).hom.hom (MvPolynomial.C a)
      = ((CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k)) ≫
          (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv ≫
            (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop).hom a := rfl
  rw [e1, key]
  rfl

private theorem w836854 (k : Type u) [Field k] (m : ℕ) {T : CommRingCat.{u}}
    (u v : Γ(w517865 k m, ⊤) ⟶ T)
    (hτ : ∀ t : Γ(Spec (CommRingCat.of k), ⊤),
      u.hom (((w382548 k m).appTop).hom t)
        = v.hom (((w382548 k m).appTop).hom t))
    (hc : ∀ j : Fin m,
      u.hom (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m)))
        = v.hom (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m)))) :
    u = v := by
  have key : ∀ w : MvPolynomial (ULift.{u} (Fin m)) k,
      u.hom ((w299622 k m).hom.hom w) = v.hom ((w299622 k m).hom.hom w) := by
    intro w
    refine MvPolynomial.induction_on
      (motive := fun z : MvPolynomial (ULift.{u} (Fin m)) k =>
        u.hom ((w299622 k m).hom.hom z) = v.hom ((w299622 k m).hom.hom z))
      w (fun a => ?_) (fun q r hq hr => ?_) (fun q i hq => ?_)
    · rw [w939687]
      exact hτ _
    · simp only [map_add]
      rw [hq, hr]
    · obtain ⟨j⟩ := i
      simp only [map_mul]
      rw [hq, w540221, hc j]
  refine CommRingCat.hom_ext (RingHom.ext fun z => ?_)
  have h := key ((w299622 k m).inv.hom z)
  rwa [w275509] at h

private theorem w078570 (t : Γ(Spec (CommRingCat.of k), ⊤)) :
    ((w679471 k m S s).appTop).hom (((w382548 k m).appTop).hom t)
      = ((w382548 k m).appTop).hom t := by
  have h : ((w679471 k m S s ≫ w382548 k m).appTop).hom t
      = ((w382548 k m).appTop).hom t :=
    congrArg (fun φ : w517865 k m ⟶ Spec (CommRingCat.of k) => (φ.appTop).hom t)
      (w679703 k m S s)
  rw [w711238] at h
  exact h

private theorem w562848 (B : w248731 π c S s) (z : Γ(w517865 k m, ⊤)) :
    (B.w667821.map.appTop).hom (((w679471 k m S s).appTop).hom z)
      = ((π.resLE U B.domain B.w806573).appTop).hom ((c.map.appTop).hom z) := by
  have h : ((B.w667821.map ≫ w679471 k m S s).appTop).hom z
      = ((π.resLE U B.domain B.w806573 ≫ c.map).appTop).hom z :=
    congrArg (fun φ : B.domain.toScheme ⟶ w517865 k m => (φ.appTop).hom z) B.comm
  rw [w711238, w711238] at h
  exact h

private theorem w341174 {Y : Scheme.{u}} {q : Y ⟶ Spec (CommRingCat.of k)}
    {W : Y.Opens} (d : w624375 q W m) (t : Γ(Spec (CommRingCat.of k), ⊤)) :
    W.topIso.hom.hom ((d.map.appTop).hom (((w382548 k m).appTop).hom t))
      = w966520 k q W (((Scheme.ΓSpecIso (CommRingCat.of k)).hom).hom t) := by
  have ha : w253563 k m
      (MvPolynomial.C (((Scheme.ΓSpecIso (CommRingCat.of k)).hom).hom t))
      = ((w382548 k m).appTop).hom t := by
    rw [← w137379 k m, w939687, w908386]
  rw [← ha]
  exact w624375.w909018 d _

private def w525719 (B : w248731 π c S s) :
    Γ(X, U) →+*
      (MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) ⧸ Ideal.span (Set.range B.w936884)) :=
  (Ideal.Quotient.mk (Ideal.span (Set.range B.w936884))).comp MvPolynomial.C

private theorem w982583 (B : w248731 π c S s) (y : Γ(X, U)) :
    w525719 B y = Ideal.Quotient.mk (Ideal.span (Set.range B.w936884)) (MvPolynomial.C y) := rfl

private theorem w867337 (B : w248731 π c S s) (y : Γ(X, U)) :
    B.w006844 (w525719 B y) = (π.appLE U B.domain B.w806573).hom y := by
  rw [w982583, w701206, w963233]

private def w498624 (B : w248731 π c S s) :
    Γ(w517865 k m, ⊤) ⟶
      CommRingCat.of
        (MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) ⧸ Ideal.span (Set.range B.w936884)) :=
  CommRingCat.ofHom
    ((MvPolynomial.eval₂Hom ((w525719 B).comp (w966520 k p U))
        (fun i : ULift.{u} (Fin m) =>
          Ideal.Quotient.mk (Ideal.span (Set.range B.w936884)) (MvPolynomial.X i))).comp
      (w299622 k m).inv.hom)

private def w296483 (B : w248731 π c S s) :
    Γ(U.toScheme, ⊤) ⟶
      CommRingCat.of
        (MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) ⧸ Ideal.span (Set.range B.w936884)) :=
  CommRingCat.ofHom ((w525719 B).comp (U.topIso.hom.hom))

private theorem w678461 (B : w248731 π c S s) (y : Γ(U.toScheme, ⊤)) :
    (w296483 B).hom y
      = Ideal.Quotient.mk (Ideal.span (Set.range B.w936884))
        (MvPolynomial.C (U.topIso.hom.hom y)) := rfl

private theorem w656323 (B : w248731 π c S s) (j : Fin m) :
    (w498624 B).hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m)))
      = Ideal.Quotient.mk (Ideal.span (Set.range B.w936884))
        (MvPolynomial.X (ULift.up j : ULift.{u} (Fin m))) := by
  have h : (w299622 k m).inv.hom
      (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m)))
      = MvPolynomial.X (ULift.up j : ULift.{u} (Fin m)) := by
    rw [← w540221 k m (ULift.up j : ULift.{u} (Fin m)), w908386]
  have h2 : (w498624 B).hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m)))
      = (MvPolynomial.eval₂Hom ((w525719 B).comp (w966520 k p U))
          (fun i : ULift.{u} (Fin m) =>
            Ideal.Quotient.mk (Ideal.span (Set.range B.w936884)) (MvPolynomial.X i)))
        ((w299622 k m).inv.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m)))) := rfl
  rw [h2, h, MvPolynomial.eval₂Hom_X']

private theorem w667555 (B : w248731 π c S s)
    (t : Γ(Spec (CommRingCat.of k), ⊤)) :
    (w498624 B).hom (((w382548 k m).appTop).hom t)
      = w525719 B (w966520 k p U
          (((Scheme.ΓSpecIso (CommRingCat.of k)).hom).hom t)) := by
  have ha : (w299622 k m).hom.hom
      (MvPolynomial.C (((Scheme.ΓSpecIso (CommRingCat.of k)).hom).hom t))
      = ((w382548 k m).appTop).hom t := by
    rw [w939687, w908386]
  have h : (w299622 k m).inv.hom (((w382548 k m).appTop).hom t)
      = MvPolynomial.C (((Scheme.ΓSpecIso (CommRingCat.of k)).hom).hom t) := by
    rw [← ha, w908386]
  have h2 : (w498624 B).hom (((w382548 k m).appTop).hom t)
      = (MvPolynomial.eval₂Hom ((w525719 B).comp (w966520 k p U))
          (fun i : ULift.{u} (Fin m) =>
            Ideal.Quotient.mk (Ideal.span (Set.range B.w936884)) (MvPolynomial.X i)))
        ((w299622 k m).inv.hom (((w382548 k m).appTop).hom t)) := rfl
  rw [h2, h, MvPolynomial.eval₂Hom_C]
  rfl

private theorem w362833 (B : w248731 π c S s) (j : Fin m) :
    (w296483 B).hom
        ((c.map.appTop).hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m))))
      = Ideal.Quotient.mk (Ideal.span (Set.range B.w936884))
        (MvPolynomial.C (c.v724479 j)) := by
  rw [w678461, ← w624375.w581783 c j]

private theorem w405230 (B : w248731 π c S s) (j : Fin m) :
    Ideal.Quotient.mk (Ideal.span (Set.range B.w936884))
        ((if j ∈ S ∧ j ≠ s then
            MvPolynomial.X (ULift.up j : ULift.{u} (Fin m)) *
              MvPolynomial.X (ULift.up s : ULift.{u} (Fin m))
          else MvPolynomial.X (ULift.up j : ULift.{u} (Fin m))) :
            MvPolynomial (ULift.{u} (Fin m)) Γ(X, U))
      = Ideal.Quotient.mk (Ideal.span (Set.range B.w936884))
        (MvPolynomial.C (c.v724479 j)) := by
  have h : Ideal.Quotient.mk (Ideal.span (Set.range B.w936884)) (B.w936884 j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
  rw [w104950, map_sub, sub_eq_zero] at h
  exact h

private theorem w293147 (B : w248731 π c S s) :
    (w679471 k m S s).appTop ≫ w498624 B = c.map.appTop ≫ w296483 B := by
  refine w836854 k m _ _ (fun t => ?_) (fun j => ?_)
  · rw [w949196, w949196, w078570,
      w667555, w678461, w341174 c t]
    rfl
  · rw [w949196, w949196, w362833]
    by_cases w839087 : j ∈ S
    · by_cases hjs : j = s
      · subst hjs
        rw [w488047, w656323]
        have hrel := w405230 B j
        rw [if_neg (by simp)] at hrel
        exact hrel
      · rw [w990975 k m S s j w839087 hjs, map_mul, w656323,
          w656323, ← map_mul]
        have hrel := w405230 B j
        rw [if_pos ⟨w839087, hjs⟩] at hrel
        exact hrel
    · rw [w503763 k m S s j w839087, w656323]
      have hrel := w405230 B j
      rw [if_neg (by tauto)] at hrel
      exact hrel

private theorem w134784 (B : w248731 π c S s)
    (hU : IsAffineOpen U)
    (hB : IsPullback B.w667821.map (π.resLE U B.domain B.w806573) (w679471 k m S s) c.map) :
    Function.Bijective B.w006844 := by
  have w581553 : IsAffine U.toScheme := hU
  have w992554 : IsAffine (CategoryTheory.Limits.pullback (w679471 k m S s) c.map) :=
    inferInstance
  have w621030 : IsAffine B.domain.toScheme := IsAffine.of_isIso hB.isoPullback.hom
  have HP : IsPushout (w679471 k m S s).appTop c.map.appTop B.w667821.map.appTop
      (π.resLE U B.domain B.w806573).appTop :=
    AlgebraicGeometry.isPushout_appTop_of_isPullback hB
  obtain ⟨Δ, hinl, hinr⟩ :
      ∃ Δ : Γ(B.domain.toScheme, ⊤) ⟶
          CommRingCat.of
            (MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) ⧸ Ideal.span (Set.range B.w936884)),
        B.w667821.map.appTop ≫ Δ = w498624 B ∧
          (π.resLE U B.domain B.w806573).appTop ≫ Δ = w296483 B :=
    ⟨HP.desc (w498624 B) (w296483 B) (w293147 B),
      HP.inl_desc _ _ _, HP.inr_desc _ _ _⟩
  have w984524 : ∀ z, Δ.hom ((B.w667821.map.appTop).hom z) = (w498624 B).hom z := by
    intro z
    have h := congrArg (fun φ => CommRingCat.Hom.hom φ z) hinl
    rw [w949196] at h
    exact h
  have w762676 : ∀ y, Δ.hom (((π.resLE U B.domain B.w806573).appTop).hom y)
      = (w296483 B).hom y := by
    intro y
    have h := congrArg (fun φ => CommRingCat.Hom.hom φ y) hinr
    rw [w949196] at h
    exact h
  have w528517 : Δ ≫ CommRingCat.ofHom B.w006844 = B.domain.topIso.hom := by
    refine HP.hom_ext ?_ ?_
    · rw [← Category.assoc, hinl]
      refine w836854 k m _ _ (fun t => ?_) (fun j => ?_)
      · rw [w949196, w949196, w667555,
          ← w341174 c t, CommRingCat.hom_ofHom, w867337,
          w656294 π U B.domain B.w806573,
          ← w562848 B (((w382548 k m).appTop).hom t),
          w078570]
      · rw [w949196, w949196, w656323,
          CommRingCat.hom_ofHom, w701206, w817804, w624375.w581783 B.w667821 j]
    · rw [← Category.assoc, hinr]
      refine CommRingCat.hom_ext (RingHom.ext fun y => ?_)
      rw [w949196, w949196, CommRingCat.hom_ofHom,
        w678461, w701206, w963233,
        w656294 π U B.domain B.w806573]
  have w229769 : ∀ z, B.w006844 (Δ.hom z) = B.domain.topIso.hom.hom z := by
    intro z
    have h := congrArg (fun φ => CommRingCat.Hom.hom φ z) w528517
    rw [w949196] at h
    exact h
  have w633072 : (Δ.hom).comp ((B.domain.topIso.inv.hom).comp B.w006844)
      = RingHom.id _ := by
    refine Ideal.Quotient.ringHom_ext ?_
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [w701206, w963233, w925340, w762676, w678461,
        w275509]
    · obtain ⟨j⟩ := i
      simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [w701206, w817804, w624375.w581783 B.w667821 j, w908386,
        w984524, w656323]
  have w551827 : ∀ q, Δ.hom (B.domain.topIso.inv.hom (B.w006844 q)) = q := by
    intro q
    have h := RingHom.congr_fun w633072 q
    simpa only [RingHom.comp_apply, RingHom.id_apply] using h
  refine ⟨fun x y hxy => ?_, fun y => ⟨Δ.hom (B.domain.topIso.inv.hom y), ?_⟩⟩
  · rw [← w551827 x, ← w551827 y, hxy]
  · rw [w229769, w275509]

theorem w666849 (B : w248731 π c S s) (hU : IsAffineOpen U)
    (hB : IsPullback B.w667821.map (π.resLE U B.domain B.w806573) (w679471 k m S s) c.map) :
    Function.Surjective B.w026246 := by
  intro y
  obtain ⟨q, hq⟩ := (w134784 B hU hB).2 y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨a, hq⟩

theorem w898563 (B : w248731 π c S s) (hU : IsAffineOpen U)
    (hB : IsPullback B.w667821.map (π.resLE U B.domain B.w806573) (w679471 k m S s) c.map) :
    RingHom.ker B.w026246 = Ideal.span (Set.range B.w936884) := by
  refine le_antisymm ?_ ?_
  · intro a ha
    have h0 : B.w006844 (Ideal.Quotient.mk (Ideal.span (Set.range B.w936884)) a) = 0 := by
      rw [w701206]
      exact RingHom.mem_ker.mp ha
    have h1 : Ideal.Quotient.mk (Ideal.span (Set.range B.w936884)) a = 0 :=
      (w134784 B hU hB).1 (by rw [h0, map_zero])
    exact (Ideal.Quotient.eq_zero_iff_mem).mp h1
  · intro a ha
    exact RingHom.mem_ker.mpr (B.w537686 a ha)

theorem w525191 (B : w248731 π c S s) (hU : IsAffineOpen U)
    (hB : IsPullback B.w667821.map (π.resLE U B.domain B.w806573) (w679471 k m S s) c.map) :
    Function.Bijective B.w006844 :=
  w134784 B hU hB

end w248731

end w947660

end
