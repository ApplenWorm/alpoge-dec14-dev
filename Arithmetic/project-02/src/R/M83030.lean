import Mathlib
import R.M00076
import R.M68617
import R.M86799
import R.M73645
import R.M97060
import R.M00989
import R.M90830
import R.M29553
import R.M91027
import R.M37445
import R.M42939
import R.M19847
import R.M99152
import R.M27649

universe u v

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

namespace w120771

theorem w814530 {X Y : Scheme.{u}} {ι : Type v} (f : X ⟶ Y)
    (I : ι → Y.IdealSheafData) (S : Finset ι) :
    (⨆ j ∈ S, I j).comap f = ⨆ j ∈ S, (I j).comap f := by
  classical
  refine Finset.induction_on S ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.iSup_insert, Finset.iSup_insert, Scheme.IdealSheafData.comap_sup, ih]

theorem w040572 {X : Scheme.{u}} {ι : Type v} (U : X.Opens)
    (I : ι → X.IdealSheafData) (S : Finset ι) :
    w360251 (⨆ j ∈ S, I j) U = ⨆ j ∈ S, w360251 (I j) U :=
  w814530 U.ι I S

private theorem w465878 {X : Scheme.{u}} [IsAffine X] (I J : Ideal Γ(X, ⊤)) :
    Scheme.IdealSheafData.ofIdealTop (I ⊔ J) =
      Scheme.IdealSheafData.ofIdealTop I ⊔ Scheme.IdealSheafData.ofIdealTop J := by
  ext U : 2
  simp [Scheme.IdealSheafData.ofIdealTop, Ideal.map_sup]

theorem w844080 (k : Type u) [Field k] (m : ℕ) (j : Fin m)
    (S : Finset (Fin m)) :
    w774289 k m (insert j S) =
      w774289 k m {j} ⊔ w774289 k m S := by
  classical
  rw [w583822, w583822, w583822,
    Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert, Finset.coe_singleton,
    Set.image_singleton, w465878]

theorem w609149 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    w774289 k m S = ⨆ j ∈ S, w774289 k m {j} := by
  classical
  refine Finset.induction_on S ?_ ?_
  · simp [w864848]
  · intro a s _ ih
    rw [w844080, ih, Finset.iSup_insert]

theorem w335881 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) (m : ℕ) (c : w624375 p U m)
    (S : Finset (Fin m)) :
    c.w230504 S = ⨆ j ∈ S, c.w230504 {j} := by
  rw [w624375.w165618, w609149, w814530]
  exact iSup_congr fun j => iSup_congr fun _ => (c.w165618 {j}).symm

theorem w744815 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ D ∈ T.boundary, ∀ x : ↥T.scheme, x ∈ D.support → w900427 D x = 1 := by
  intro T hT D hD x hx
  have : AlgebraicGeometry.Smooth T.w011900 := hT.smooth
  obtain ⟨_, hpos⟩ := (w992416 T.w011900 T.boundary).1 hT.w240350
  obtain ⟨U, hxU, m, c, a, _, hnone, hsome⟩ := (hpos x).w196662
  obtain ⟨i, hi, w793388⟩ := List.mem_iff_getElem.1 hD
  cases hai : a i with
  | none =>
      refine absurd hx (w042609 D U ?_ x hxU)
      rw [← w793388]
      exact hnone i hi hai
  | some t =>
      obtain ⟨V, m', hxV, hVU', hV, -⟩ := w575558 T.w011900 x U hxU
      have w641463 : w360251 D U = c.w230504 {t} := by
        rw [← w793388]
        exact hsome i hi t hai
      have w149565 : w360251 D V = (c.v243971 hVU').w230504 {t} :=
        w575961 hVU' c D {t} w641463
      exact w583170 T.w011900 hV
        (c.v243971 hVU') t D w149565 x hxV hx

theorem w906362 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ J : Finset (Fin T.boundary.length),
      AlgebraicGeometry.Smooth ((w265349 T.boundary J).subschemeι ≫ T.w011900) := by
  classical
  intro T hT J
  refine w862970 (p := T.w011900) (w265349 T.boundary J) ?_
  intro x hx
  obtain ⟨_, hpos⟩ := (w992416 T.w011900 T.boundary).1 hT.w240350
  obtain ⟨U, hxU, m, c, a, _, hnone, hsome⟩ := (hpos x).w196662
  have hle : ∀ j ∈ J, T.boundary.get j ≤ w265349 T.boundary J := by
    intro j hj
    rw [w303932]
    exact le_iSup₂ (f := fun j (_ : j ∈ J) => T.boundary.get j) j hj
  have hxj : ∀ j ∈ J, x ∈ (T.boundary.get j).support := by
    intro j hj
    rw [w784718]
    intro hcon
    have h2 := w249284 (hle j hj) x
    rw [hcon] at h2
    exact (w784718 _ _).1 hx (top_le_iff.1 h2)
  have w085739 : ∀ j ∈ J, ∃ t : Fin m, a (j : ℕ) = some t := by
    intro j hj
    cases haj : a (j : ℕ) with
    | none =>
        refine absurd (hxj j hj)
          (w042609 _ U ?_ x hxU)
        rw [List.get_eq_getElem]
        exact hnone (j : ℕ) j.isLt haj
    | some t => exact ⟨t, rfl⟩
  refine ⟨U, hxU, m, c, J.biUnion (fun j => (a (j : ℕ)).toFinset), ?_⟩
  have h1 : w360251 (w265349 T.boundary J) U
      = ⨆ j ∈ J, w360251 (T.boundary.get j) U := by
    rw [w303932]
    exact w040572 U (fun j => T.boundary.get j) J
  have h2 : c.w230504 (J.biUnion (fun j => (a (j : ℕ)).toFinset))
      = ⨆ t ∈ J.biUnion (fun j => (a (j : ℕ)).toFinset), c.w230504 {t} :=
    w335881 T.w011900 U m c _
  rw [h1, h2]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun j => iSup_le fun hj => ?_
    obtain ⟨t, ht⟩ := w085739 j hj
    have hres : w360251 (T.boundary.get j) U = c.w230504 {t} := by
      rw [List.get_eq_getElem]
      exact hsome (j : ℕ) j.isLt t ht
    have htS : t ∈ J.biUnion (fun j => (a (j : ℕ)).toFinset) :=
      Finset.mem_biUnion.2 ⟨j, hj, by simp [ht]⟩
    rw [hres]
    exact le_iSup₂
      (f := fun t (_ : t ∈ J.biUnion (fun j => (a (j : ℕ)).toFinset)) =>
        c.w230504 ({t} : Finset (Fin m))) t htS
  · refine iSup_le fun t => iSup_le fun htS => ?_
    obtain ⟨j, hj, w271128⟩ := Finset.mem_biUnion.1 htS
    have ht : a (j : ℕ) = some t := Option.mem_def.1 (Option.mem_toFinset.1 w271128)
    have hres : w360251 (T.boundary.get j) U = c.w230504 {t} := by
      rw [List.get_eq_getElem]
      exact hsome (j : ℕ) j.isLt t ht
    rw [← hres]
    exact le_iSup₂ (f := fun j (_ : j ∈ J) => w360251 (T.boundary.get j) U) j hj

end w120771

end w947660

end
