import Mathlib
import R.M92452
import R.M09175
import R.M61719
import R.M12063
import R.M08249
import R.M64734
import R.M20159
import R.M05136
import R.M31313
import R.M95276

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace w947660

namespace w405433

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {w864074 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType w864074]
  {S S' : w534533 k Y w864074}

theorem w483385 (P : w405433 S S') {i : ℕ} (hi : i ≤ S.v725453) : i ≤ S'.v725453 := by
  rw [← P.w765717]; exact hi

theorem w125517 (P : w405433 S S') {i : ℕ} (hi : i < S.v725453) : i < S'.v725453 := by
  rw [← P.w765717]; exact hi

private def w357575 (P : w405433 S S') [AlgebraicGeometry.IsReduced Y] :
    ∀ i : ℕ, i ≤ S'.v725453 → (S.w150375 i ≅ S'.w150375 i) := fun i =>
  Nat.rec (motive := fun n => n ≤ S'.v725453 → (S.w150375 n ≅ S'.w150375 n))
    (fun _ => eqToIso (S.w936201.trans S'.w936201.symm))
    (fun n ih hn => coprod.mapIso (ih (Nat.le_of_succ_le hn))
      (P.w667589 n (lt_of_lt_of_le (Nat.lt_succ_self n) hn))) i

theorem w518710 (P : w405433 S S')
    [AlgebraicGeometry.IsReduced Y] :
    ∃ e : ∀ i : ℕ, i ≤ S'.v725453 → (S.w150375 i ≅ S'.w150375 i),
      (∀ h : (0 : ℕ) ≤ S'.v725453,
          (e 0 h).hom = eqToHom (S.w936201.trans S'.w936201.symm)) ∧
      (∀ (i : ℕ) (hi : i < S'.v725453),
          S.w768930 i ≫ (e (i + 1) hi).hom = (e i hi.le).hom ≫ S'.w768930 i) ∧
      (∀ (i : ℕ) (hi : i < S'.v725453),
          S.w391911 i ≫ (e (i + 1) hi).hom =
            (P.w667589 i hi).hom ≫ S'.w391911 i) := by
  refine ⟨w357575 P, fun _ => rfl, ?_, ?_⟩
  · intro i hi
    show (coprod.inl : S.w150375 i ⟶ S.w150375 i ⨿ S.w461403 i) ≫
        coprod.map (w357575 P i hi.le).hom (P.w667589 i hi).hom =
      (w357575 P i hi.le).hom ≫
        (coprod.inl : S'.w150375 i ⟶ S'.w150375 i ⨿ S'.w461403 i)
    simp
  · intro i hi
    show (coprod.inr : S.w461403 i ⟶ S.w150375 i ⨿ S.w461403 i) ≫
        coprod.map (w357575 P i hi.le).hom (P.w667589 i hi).hom =
      (P.w667589 i hi).hom ≫
        (coprod.inr : S'.w461403 i ⟶ S'.w150375 i ⨿ S'.w461403 i)
    simp

def w013806 (P : w405433 S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i ≤ S'.v725453) : S.w150375 i ≅ S'.w150375 i :=
  P.w518710.choose i hi

theorem w794398 (P : w405433 S S') [AlgebraicGeometry.IsReduced Y]
    (h : (0 : ℕ) ≤ S'.v725453) :
    (P.w013806 0 h).hom =
      eqToHom (S.w936201.trans S'.w936201.symm) :=
  P.w518710.choose_spec.1 h

@[reassoc]
theorem w577657 (P : w405433 S S')
    [AlgebraicGeometry.IsReduced Y] (i : ℕ) (hi : i < S'.v725453) :
    S.w768930 i ≫ (P.w013806 (i + 1) hi).hom =
      (P.w013806 i hi.le).hom ≫ S'.w768930 i :=
  P.w518710.choose_spec.2.1 i hi

@[reassoc]
theorem w414397 (P : w405433 S S')
    [AlgebraicGeometry.IsReduced Y] (i : ℕ) (hi : i < S'.v725453) :
    S.w391911 i ≫ (P.w013806 (i + 1) hi).hom =
      (P.w667589 i hi).hom ≫ S'.w391911 i :=
  P.w518710.choose_spec.2.2 i hi

def w442092 (P : w405433 S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i ≤ S'.v725453) : S.w755321 i ≅ S'.w755321 i :=
  coprod.mapIso (P.w816540 i hi) (P.w013806 i hi)

theorem w694702 (P : w405433 S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i ≤ S'.v725453) :
    (P.w442092 i hi).hom =
      coprod.map (P.w816540 i hi).hom (P.w013806 i hi).hom := rfl

@[reassoc]
theorem w860951 (P : w405433 S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i ≤ S'.v725453) :
    (coprod.inl : S.w917469 i ⟶ S.w755321 i) ≫ (P.w442092 i hi).hom =
      (P.w816540 i hi).hom ≫ (coprod.inl : S'.w917469 i ⟶ S'.w755321 i) := by
  rw [P.w694702 i hi]
  simp

@[reassoc]
theorem w074917 (P : w405433 S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i ≤ S'.v725453) :
    (coprod.inr : S.w150375 i ⟶ S.w755321 i) ≫ (P.w442092 i hi).hom =
      (P.w013806 i hi).hom ≫ (coprod.inr : S'.w150375 i ⟶ S'.w755321 i) := by
  rw [P.w694702 i hi]
  simp

private theorem w384990 {A B : Scheme.{u}} (e : A ≅ B) (I : B.IdealSheafData) :
    (I.comap e.hom).comap e.inv = I := by
  rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id, Scheme.IdealSheafData.comap_id]

private theorem w469526 {A B : Scheme.{u}} (e : A ≅ B) (I : A.IdealSheafData) :
    (I.comap e.inv).comap e.hom = I := by
  rw [← Scheme.IdealSheafData.comap_comp, e.hom_inv_id, Scheme.IdealSheafData.comap_id]

private theorem w429896 {A B A' B' : Scheme.{u}} (eA : A ≅ A') (eB : B ≅ B')
    (u : A ⟶ B) (u' : A' ⟶ B') (hcomm : u ≫ eB.hom = eA.hom ≫ u')
    (J : A'.IdealSheafData) :
    (J.map u').comap eB.hom = (J.comap eA.hom).map u := by
  have hcomm' : u' ≫ eB.inv = eA.inv ≫ u := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← hcomm, Category.assoc, eB.hom_inv_id,
      Category.comp_id]
  refine le_antisymm ?_ ?_
  · rw [Scheme.IdealSheafData.le_map_iff_comap_le, ← Scheme.IdealSheafData.comap_comp, hcomm,
      Scheme.IdealSheafData.comap_comp]
    exact Scheme.IdealSheafData.comap_mono _
      (Scheme.IdealSheafData.le_map_iff_comap_le.mp le_rfl)
  · have key : ((J.comap eA.hom).map u).comap eB.inv ≤ J.map u' := by
      rw [Scheme.IdealSheafData.le_map_iff_comap_le, ← Scheme.IdealSheafData.comap_comp, hcomm',
        Scheme.IdealSheafData.comap_comp]
      have h2 : (((J.comap eA.hom).map u).comap u).comap eA.inv ≤
          (J.comap eA.hom).comap eA.inv :=
        Scheme.IdealSheafData.comap_mono eA.inv
          (Scheme.IdealSheafData.le_map_iff_comap_le.mp
            (le_rfl : (J.comap eA.hom).map u ≤ (J.comap eA.hom).map u))
      rw [w384990 eA J] at h2
      exact h2
    have h3 : (((J.comap eA.hom).map u).comap eB.inv).comap eB.hom ≤
        (J.map u').comap eB.hom :=
      Scheme.IdealSheafData.comap_mono eB.hom key
    rwa [w469526 eB] at h3

theorem w246370 (P : w405433 S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i < S'.v725453) :
    (S'.w421159 i).comap (P.w442092 i hi.le).hom = S.w421159 i := by
  have h := w429896 (P.w816540 i hi.le) (P.w442092 i hi.le)
      (coprod.inl : S.w917469 i ⟶ S.w755321 i)
      (coprod.inl : S'.w917469 i ⟶ S'.w755321 i)
      (P.w860951 i hi.le) (S'.w531818 i)
  rw [P.w533730 i hi] at h
  exact h

private theorem w689051 (P : w405433 S S')
    [AlgebraicGeometry.IsReduced Y] (i : ℕ) (hi : i < S'.v725453) :
    (P.w442092 (i + 1) hi).hom ≫ S'.v735209 i
      = S.v735209 i ≫ (P.w442092 i hi.le).hom := by
  refine coprod.hom_ext ?_ ?_
  · rw [P.w860951_assoc (i + 1) hi, S'.w431206 i, S.w830248 i,
      P.w860951 i hi.le]
    exact P.w677523_assoc i hi _
  · refine S.w873324 i ?_ ?_
    · rw [P.w074917_assoc (i + 1) hi, P.w577657_assoc i hi,
        S'.w143590 i, S.w894464 i,
        P.w074917 i hi.le]
    · rw [P.w074917_assoc (i + 1) hi, P.w414397_assoc i hi,
        S'.w410422 i, S.w032925 i,
        P.w860951 i hi.le]
      exact P.w882024_assoc i hi _

theorem w838814 (P : w405433 S S') [AlgebraicGeometry.IsReduced Y]
    (h : S.w336351) (h' : S'.w336351) :
    (S.w344573 h).v472058 (S'.w344573 h') := by
  refine ⟨P.w765717, fun i hi => P.w442092 i (P.w483385 hi), ?_, ?_, ?_⟩
  · show (P.w442092 0 (Nat.zero_le _)).hom ≫ S'.w674280.hom = S.w674280.hom
    refine coprod.hom_ext ?_ ?_
    · rw [P.w860951_assoc 0 (Nat.zero_le _), S'.w431184,
        S.w431184]
      exact P.w107856
    · have hB : IsInitial (S.w150375 0) := initialIsInitial
      exact hB.hom_ext _ _
  · intro i hi
    rw [w542214 S' h' i, w542214 S h i]
    exact P.w689051 i (P.w125517 hi)
  · intro i hi
    exact P.w246370 i (P.w125517 hi)

theorem w204880 (P : w405433 S S') [AlgebraicGeometry.IsReduced Y]
    (h : S.w336351) (h' : S'.w336351) :
    (S.w124268 h).v472058 (S'.w124268 h') :=
  (P.w838814 h h').w284677

end w405433

end w947660

end
