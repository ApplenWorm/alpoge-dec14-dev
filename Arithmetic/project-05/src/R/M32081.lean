import Mathlib
import R.M92452
import R.M61719
import R.M08729
import R.M86516
import R.M59985
import R.M97060
import R.M93428
import R.M88821
import R.M32762
import R.M87881
import R.M64701
import R.M21731
import R.M39239
import R.M56705
import R.M30912
import R.M04974
import R.M01475
import R.M20159
import R.M31313
import R.M95276
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

private def w128138 (k : Type u) [Field k] {N M : Type u} (σ : N ≃ M) :
    w776099 k M ≅ w776099 k N where
  hom := AffineSpace.reindex σ (Spec (CommRingCat.of k))
  inv := AffineSpace.reindex σ.symm (Spec (CommRingCat.of k))
  hom_inv_id := by
    refine AffineSpace.hom_ext ?_ ?_
    · simp
    · intro i
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.reindex_appTop_coord,
        AffineSpace.reindex_appTop_coord, Equiv.apply_symm_apply]
      simp
  inv_hom_id := by
    refine AffineSpace.hom_ext ?_ ?_
    · simp
    · intro i
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.reindex_appTop_coord,
        AffineSpace.reindex_appTop_coord, Equiv.symm_apply_apply]
      simp

private def w145168 (n m : ℕ) :
    ULift.{u, 0} (Fin (n + m)) ≃ ULift.{u, 0} (Fin n ⊕ Fin m) :=
  Equiv.ulift.trans (finSumFinEquiv.symm.trans Equiv.ulift.symm)

private theorem w654807 (k : Type u) [Field k] (N : Type u)
    [Finite N] : AlgebraicGeometry.LocallyOfFiniteType (w643991 k N) := by
  unfold w643991
  infer_instance

private theorem w913743 (k : Type u) [Field k] (N : Type u) :
    AlgebraicGeometry.QuasiCompact (w643991 k N) := by
  unfold w643991
  infer_instance

private theorem w277895 (k : Type u) [Field k] (N : Type u) :
    IrreducibleSpace ↥(w776099 k N) := by
  have : IrreducibleSpace ↥(Spec (CommRingCat.of k)) :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum k))
  infer_instance

private theorem w095372 {X Y : Scheme.{u}} (f : X ⟶ Y) (hf : CategoryTheory.IsIso f) :
    AlgebraicGeometry.Flat f := by
  have := hf
  have : AlgebraicGeometry.IsOpenImmersion f := inferInstance
  infer_instance

private theorem w063225 (w851393 : w940945.{u}) (k : Type u) [Field k]
    [CharZero k] (X : Scheme.{u}) (q : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth q] [AlgebraicGeometry.LocallyOfFiniteType q]
    [AlgebraicGeometry.QuasiCompact q] (I J : X.IdealSheafData) (hI : w378854 I)
    (w513829 : w378854 J) (E F : List X.IdealSheafData) (hE : w059955 q E)
    (hF : w059955 q F) (hIJ : I = J) (hEF : E = F) :
    (w851393 k X q I hI E hE).tow129261 = (w851393 k X q J w513829 F hF).tow129261 := by
  subst hIJ
  subst hEF
  rfl

theorem w003273 (w387345 : w650846.{u}) (k : Type u)
    [Field k] (n m : ℕ) :
    AlgebraicGeometry.Smooth (w643991 k (ULift.{u, 0} (Fin n ⊕ Fin m))) := by
  have hs : AlgebraicGeometry.Smooth (w643991 k (ULift.{u, 0} (Fin (n + m)))) :=
    w387345 k (n + m)
  have h : AffineSpace.reindex (w145168 n m) (Spec (CommRingCat.of k)) ≫
      w643991 k (ULift.{u, 0} (Fin (n + m))) =
      w643991 k (ULift.{u, 0} (Fin n ⊕ Fin m)) := by
    simp [w643991]
  have : CategoryTheory.IsIso (AffineSpace.reindex (w145168 n m) (Spec (CommRingCat.of k))) :=
    ⟨AffineSpace.reindex (w145168 n m).symm (Spec (CommRingCat.of k)),
      (w128138 k (w145168 n m)).hom_inv_id,
      (w128138 k (w145168 n m)).inv_hom_id⟩
  have hiso : AlgebraicGeometry.Smooth
      (AffineSpace.reindex (w145168 n m) (Spec (CommRingCat.of k))) :=
    inferInstance
  rw [← h]
  exact MorphismProperty.comp_mem (@AlgebraicGeometry.Smooth) _ _ hiso hs

theorem w487959 (w851393 : w940945.{u}) (hAlg : w969571 w851393)
    (hw : w676762 w851393) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] (D D' : w716446 k Y p)
    (Φ : D.w210473 ≅ D'.w210473) (hΦ : Φ.hom ≫ D'.w398194 = D.w398194)
    (w246726 : D.emb ≫ Φ.hom = D'.emb) :
    (w315263 w851393 hw k Y p D).v472058 (w315263 w851393 hw k Y p D') := by
  have : AlgebraicGeometry.QuasiCompact D.emb := inferInstance
  have : AlgebraicGeometry.QuasiCompact D'.emb := inferInstance
  have hiso : CategoryTheory.IsIso Φ.inv := ⟨Φ.hom, Φ.inv_hom_id, Φ.hom_inv_id⟩
  have : AlgebraicGeometry.Flat Φ.inv := w095372 Φ.inv hiso
  have : AlgebraicGeometry.Smooth Φ.inv := inferInstance
  have hsq : D'.emb ≫ Φ.inv = D.emb := by
    rw [← w246726, Category.assoc, Φ.hom_inv_id, Category.comp_id]
  have w348569 : IsPullback (𝟙 Y) D'.emb D.emb Φ.inv :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, hsq]⟩
  have w441061 : D'.emb.ker = D.emb.ker.comap Φ.inv := w900051 w348569
  have w136777 : Φ.inv ≫ D.w398194 = D'.w398194 := by
    rw [← hΦ, ← Category.assoc, Φ.inv_hom_id, Category.id_comp]
  have hI' : w378854 (D.emb.ker.comap Φ.inv) := by
    rw [← w441061]
    exact D'.w607529
  have w734957 := hAlg.w903435 k D.w210473 D.w398194 D.emb.ker
    D.w607529 ([] : List D.w210473.IdealSheafData) D.w113245
    D'.w210473 D'.w398194 Φ.inv w136777 hI' D'.w113245
  have hseq : (w851393 k D'.w210473 D'.w398194 D'.emb.ker D'.w607529
        ([] : List D'.w210473.IdealSheafData) D'.w113245).tow129261 =
      (w851393 k D'.w210473 D'.w398194 (D.emb.ker.comap Φ.inv) hI'
        (List.map (fun Z => Z.comap Φ.inv) ([] : List D.w210473.IdealSheafData))
        D'.w113245).tow129261 :=
    w063225 w851393 k D'.w210473 D'.w398194 _ _ _ _ _ _ _ _ w441061 rfl
  have w526670 : w543961 Φ.inv (D'.w386473 w851393).w481659
      (D.w386473 w851393).w481659 := by
    rw [w716446.w986024, w716446.w986024, hseq]
    exact w734957
  have w083508 : IsPullback (𝟙 Y) (D'.w386473 w851393).emb (D.w386473 w851393).emb Φ.inv :=
    w348569
  have w184909 : CategoryTheory.IsIso
      (show (D'.w386473 w851393).w210473 ⟶ (D.w386473 w851393).w210473 from Φ.inv) :=
    ⟨Φ.hom, Φ.inv_hom_id, Φ.hom_inv_id⟩
  have w209512 : AlgebraicGeometry.Flat
      (show (D'.w386473 w851393).w210473 ⟶ (D.w386473 w851393).w210473 from Φ.inv) :=
    w095372 _ w184909
  have hres : w543961 (𝟙 Y) (w315263 w851393 hw k Y p D')
      (w315263 w851393 hw k Y p D) :=
    w367756.w170922
      (w152626 (D.w386473 w851393) (D'.w386473 w851393) Φ.inv (𝟙 Y)
        w083508 w526670) (hw k Y p D) (hw k Y p D')
  exact (w690080 _ _ hres
    (w521582 w851393 hw k Y p D)).symm

def w155796 : Prop :=
  ∀ (k : Type u) [Field k] (X X' : Scheme.{u}) (q : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth q] (τ : X ⟶ X') [AlgebraicGeometry.IsClosedImmersion τ] (c : ℕ),
    w368123 q τ c → w626325 q τ c

def w783156 : Prop :=
  ∀ (k : Type u) [Field k] (n m : ℕ),
    w368123 (w643991 k (ULift.{u, 0} (Fin n ⊕ Fin m)))
        (w918657 k n m) m ∧
      w368123 (w643991 k (ULift.{u, 0} (Fin n ⊕ Fin m)))
        (w288343 k n m) n

theorem w935536 (w851393 : w940945.{u}) (hAlg : w969571 w851393)
    (hw : w676762 w851393) (w387345 : w650846.{u})
    (hcmp : w429462.{u}) (w875786 : w155796.{u})
    (w745081 : w783156.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] (D D' : w716446 k Y p)
    (P : w537749 D) (P' : w537749 D') :
    (w315263 w851393 hw k Y p D).v472058 (w315263 w851393 hw k Y p D') := by
  have hsA : AlgebraicGeometry.Smooth (w643991 k (ULift.{u, 0} (Fin P.dim))) :=
    w387345 k P.dim
  have w901043 : AlgebraicGeometry.Smooth (w643991 k (ULift.{u, 0} (Fin P'.dim))) :=
    w387345 k P'.dim
  have hsB : AlgebraicGeometry.Smooth
      (w643991 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim))) :=
    w003273 w387345 k P.dim P'.dim
  have := w654807 k (ULift.{u, 0} (Fin P.dim))
  have := w654807 k (ULift.{u, 0} (Fin P'.dim))
  have := w654807 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim))
  have := w913743 k (ULift.{u, 0} (Fin P.dim))
  have := w913743 k (ULift.{u, 0} (Fin P'.dim))
  have := w913743 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim))
  have := w277895 k (ULift.{u, 0} (Fin P.dim))
  have := w277895 k (ULift.{u, 0} (Fin P'.dim))
  have := w277895 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim))
  have w441015 : AlgebraicGeometry.IsClosedImmersion (w918657 k P.dim P'.dim) :=
    w336930 k P.dim P'.dim
  have w697564 : AlgebraicGeometry.IsClosedImmersion (w288343 k P.dim P'.dim) :=
    w655030 k P.dim P'.dim
  have : AlgebraicGeometry.IsClosedImmersion (D.emb ≫ P.toAffine) := inferInstance
  have : AlgebraicGeometry.IsClosedImmersion (D'.emb ≫ P'.toAffine) := inferInstance
  have w174800 : w378854 (Scheme.Hom.ker (D.emb ≫ P.toAffine)) :=
    w248262 D.emb P.toAffine D.w607529
  have w664987 : w378854 (Scheme.Hom.ker (D'.emb ≫ P'.toAffine)) :=
    w248262 D'.emb P'.toAffine D'.w607529
  have w330791 : w059955 (w643991 k (ULift.{u, 0} (Fin P.dim)))
      ([] : List (w776099 k (ULift.{u, 0} (Fin P.dim))).IdealSheafData) :=
    w215506 (w643991 k (ULift.{u, 0} (Fin P.dim)))
  have w319457 : w059955 (w643991 k (ULift.{u, 0} (Fin P'.dim)))
      ([] : List (w776099 k (ULift.{u, 0} (Fin P'.dim))).IdealSheafData) :=
    w215506 (w643991 k (ULift.{u, 0} (Fin P'.dim)))
  have w632217 : w059955 (w643991 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      ([] : List
        (w776099 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim))).IdealSheafData) :=
    w215506 (w643991 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
  have w044914 : w626325 (w643991 k (ULift.{u, 0} (Fin P.dim)))
      P.toAffine P.w640955 :=
    w875786 k D.w210473 (w776099 k (ULift.{u, 0} (Fin P.dim)))
      (w643991 k (ULift.{u, 0} (Fin P.dim))) P.toAffine P.w640955
      P.w258245
  have w224233 : w626325 (w643991 k (ULift.{u, 0} (Fin P'.dim)))
      P'.toAffine P'.w640955 :=
    w875786 k D'.w210473 (w776099 k (ULift.{u, 0} (Fin P'.dim)))
      (w643991 k (ULift.{u, 0} (Fin P'.dim))) P'.toAffine P'.w640955
      P'.w258245
  have w812692 : w378854
      (Scheme.Hom.ker ((D.emb ≫ P.toAffine) ≫ w918657 k P.dim P'.dim)) :=
    w248262 (D.emb ≫ P.toAffine) (w918657 k P.dim P'.dim) w174800
  have w286638 : w378854
      (Scheme.Hom.ker ((D'.emb ≫ P'.toAffine) ≫ w288343 k P.dim P'.dim)) :=
    w248262 (D'.emb ≫ P'.toAffine) (w288343 k P.dim P'.dim) w664987
  have w035166 : w626325
      (w643991 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (w918657 k P.dim P'.dim) P'.dim :=
    w875786 k (w776099 k (ULift.{u, 0} (Fin P.dim)))
      (w776099 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (w643991 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (w918657 k P.dim P'.dim) P'.dim (w745081 k P.dim P'.dim).1
  have w998508 : w626325
      (w643991 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (w288343 k P.dim P'.dim) P.dim :=
    w875786 k (w776099 k (ULift.{u, 0} (Fin P'.dim)))
      (w776099 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (w643991 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (w288343 k P.dim P'.dim) P.dim (w745081 k P.dim P'.dim).2
  have w309833 : AlgebraicGeometry.IsClosedImmersion
      (show (D.v643155 (w776099 k (ULift.{u, 0} (Fin P.dim)))
            (w643991 k (ULift.{u, 0} (Fin P.dim))) P.toAffine P.w672433
            w174800 w330791).w210473 ⟶
          w776099 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)) from
        w918657 k P.dim P'.dim) :=
    w336930 k P.dim P'.dim
  have w095517 : AlgebraicGeometry.IsClosedImmersion
      (show (D'.v643155 (w776099 k (ULift.{u, 0} (Fin P'.dim)))
            (w643991 k (ULift.{u, 0} (Fin P'.dim))) P'.toAffine P'.w672433
            w664987 w319457).w210473 ⟶
          w776099 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)) from
        w288343 k P.dim P'.dim) :=
    w655030 k P.dim P'.dim
  have e1 := D.w950375 w851393 hAlg hw
    (w776099 k (ULift.{u, 0} (Fin P.dim)))
    (w643991 k (ULift.{u, 0} (Fin P.dim))) P.toAffine P.w672433 w174800 w330791
    P.w640955 P.w302978 w044914
  have e2 := (D.v643155 (w776099 k (ULift.{u, 0} (Fin P.dim)))
      (w643991 k (ULift.{u, 0} (Fin P.dim))) P.toAffine P.w672433 w174800
      w330791).w950375 w851393 hAlg hw
      (w776099 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (w643991 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (w918657 k P.dim P'.dim) (w167544 k P.dim P'.dim) w812692 w632217
      P'.dim P'.w943592 w035166
  have w791086 := D'.w950375 w851393 hAlg hw
    (w776099 k (ULift.{u, 0} (Fin P'.dim)))
    (w643991 k (ULift.{u, 0} (Fin P'.dim))) P'.toAffine P'.w672433 w664987
    w319457 P'.w640955 P'.w302978 w224233
  have w376330 := (D'.v643155 (w776099 k (ULift.{u, 0} (Fin P'.dim)))
      (w643991 k (ULift.{u, 0} (Fin P'.dim))) P'.toAffine P'.w672433 w664987
      w319457).w950375 w851393 hAlg hw
      (w776099 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (w643991 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (w288343 k P.dim P'.dim) (w565641 k P.dim P'.dim) w286638 w632217
      P.dim P.w943592 w998508
  have hc1 : (D.emb ≫ P.toAffine) ≫ w643991 k (ULift.{u, 0} (Fin P.dim)) = p := by
    rw [Category.assoc, P.w672433, D.comp_eq]
  have w009678 : (D'.emb ≫ P'.toAffine) ≫ w643991 k (ULift.{u, 0} (Fin P'.dim)) = p := by
    rw [Category.assoc, P'.w672433, D'.comp_eq]
  obtain ⟨Φ, w133111, w533180⟩ :=
    hcmp k Y p P.dim P'.dim (D.emb ≫ P.toAffine) (D'.emb ≫ P'.toAffine) hc1 w009678
  have w967954 : (D.emb ≫ P.toAffine) ≫ w918657 k P.dim P'.dim =
      AffineSpace.homOfVector p (w344130 P.dim P'.dim (D.emb ≫ P.toAffine)) :=
    w692535 P.dim P'.dim p (D.emb ≫ P.toAffine) hc1
  have w363840 : (D'.emb ≫ P'.toAffine) ≫ w288343 k P.dim P'.dim =
      AffineSpace.homOfVector p (w007219 P.dim P'.dim (D'.emb ≫ P'.toAffine)) :=
    w614700 P.dim P'.dim p (D'.emb ≫ P'.toAffine) w009678
  have hfin : ((D.emb ≫ P.toAffine) ≫ w918657 k P.dim P'.dim) ≫ Φ.hom =
      (D'.emb ≫ P'.toAffine) ≫ w288343 k P.dim P'.dim := by
    rw [w967954, w363840]
    exact w533180
  have w694113 := w487959 w851393 hAlg hw k Y p
    ((D.v643155 (w776099 k (ULift.{u, 0} (Fin P.dim)))
        (w643991 k (ULift.{u, 0} (Fin P.dim))) P.toAffine P.w672433 w174800
        w330791).v643155 (w776099 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
        (w643991 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
        (w918657 k P.dim P'.dim) (w167544 k P.dim P'.dim) w812692 w632217)
    ((D'.v643155 (w776099 k (ULift.{u, 0} (Fin P'.dim)))
        (w643991 k (ULift.{u, 0} (Fin P'.dim))) P'.toAffine P'.w672433 w664987
        w319457).v643155 (w776099 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
        (w643991 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
        (w288343 k P.dim P'.dim) (w565641 k P.dim P'.dim) w286638 w632217)
    Φ w133111 hfin
  exact e1.trans (e2.trans (w694113.trans (w791086.trans w376330).symm))

theorem w052592 (w851393 : w940945.{u}) (hAlg : w969571 w851393)
    (hw : w676762 w851393) (w387345 : w650846.{u})
    (hcmp : w429462.{u}) (w875786 : w155796.{u})
    (w745081 : w783156.{u}) :
    (w315263 w851393 hw).w991394 := by
  intro k _ _ Y p _ _ _ _ D D' P P'
  exact w935536 w851393 hAlg hw w387345 hcmp w875786 w745081 k Y p D D' P P'

end w947660

end
