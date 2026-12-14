import Mathlib
import R.M17658
import R.M91027
import R.M50169
import R.M42939
import R.M20838
import R.M63390
import R.M19847
import R.M99152

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

namespace w067216

variable {X : Scheme.{u}}

private theorem w908432 {Z : Scheme.{u}} {n : ℕ} (f : Fin n → Z.IdealSheafData) :
    (List.ofFn f).foldr (· * ·) ⊤ = ∏ i, f i := by
  rw [← Scheme.IdealSheafData.one_eq_top]
  exact List.prod_ofFn

private theorem w156661 {Y Z : Scheme.{u}} (φ : Y ⟶ Z)
    (s : Set Z.IdealSheafData) (t : Set Y.IdealSheafData)
    (hst : ∀ A ∈ s, A.comap φ ∈ t) {w : Z.IdealSheafData}
    (hw : w ∈ Submonoid.closure s) : w.comap φ ∈ Submonoid.closure t := by
  induction hw using Submonoid.closure_induction with
  | mem A hA => exact Submonoid.subset_closure (hst A hA)
  | one =>
      have w313712 : (1 : Z.IdealSheafData).comap φ = 1 := by
        simp [Scheme.IdealSheafData.one_eq_top]
      rw [w313712]
      exact one_mem _
  | mul a b _ _ iha ihb =>
      rw [Scheme.IdealSheafData.w918994]
      exact mul_mem iha ihb

private theorem w424158 (E : List X.IdealSheafData) (U : X.Opens) :
    (fun D : X.IdealSheafData => D.comap U.ι) '' {D | D ∈ E} =
      Set.range (fun i : Fin E.length => (E.get i).comap U.ι) := by
  ext w
  constructor
  · rintro ⟨D, hD, rfl⟩
    obtain ⟨i, hi, w952469⟩ := List.mem_iff_getElem.mp hD
    exact ⟨⟨i, hi⟩, by simp [w952469]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨E.get i, by simp, rfl⟩

private theorem w609807 (E : List X.IdealSheafData) (M : X.IdealSheafData)
    (x : ↥X) :
    w418672 E M x ↔ ∃ U : X.Opens, x ∈ U ∧ ∃ a : Fin E.length → ℕ,
      M.comap U.ι =
        (List.ofFn (fun i : Fin E.length => (E.get i).comap U.ι ^ a i)).foldr (· * ·) ⊤ :=
  Iff.rfl

theorem w246967 (E : List X.IdealSheafData) (M : X.IdealSheafData)
    (x : ↥X) :
    w418672 E M x ↔ ∃ U : X.Opens, x ∈ U ∧
      M.comap U.ι ∈
        Submonoid.closure ((fun D : X.IdealSheafData => D.comap U.ι) '' {D | D ∈ E}) := by
  rw [w609807]
  constructor
  · rintro ⟨U, hxU, a, ha⟩
    refine ⟨U, hxU, ?_⟩
    rw [w424158, ha, w908432, Submonoid.mem_closure_range_iff_of_fintype]
    exact ⟨a, rfl⟩
  · rintro ⟨U, hxU, hmem⟩
    rw [w424158, Submonoid.mem_closure_range_iff_of_fintype] at hmem
    obtain ⟨a, ha⟩ := hmem
    refine ⟨U, hxU, a, ?_⟩
    rw [w908432, ha]

theorem w418672.mono {E E' : List X.IdealSheafData}
    (h : ∀ D ∈ E, D ≠ ⊤ → D ∈ E') {M : X.IdealSheafData} {x : ↥X}
    (hM : w418672 E M x) :
    w418672 E' M x := by
  obtain ⟨U, hxU, hmem⟩ := (w246967 E M x).mp hM
  refine (w246967 E' M x).mpr ⟨U, hxU, ?_⟩
  refine Submonoid.closure_le.mpr ?_ hmem
  rintro w hw
  obtain ⟨D, hD, w188873⟩ := hw
  have w785712 : D.comap U.ι = w := w188873
  subst w785712
  by_cases w012884 : D = ⊤
  · have w313712 : D.comap U.ι = 1 := by
      simp [w012884, Scheme.IdealSheafData.one_eq_top]
    rw [w313712]
    exact SetLike.mem_coe.mpr (one_mem _)
  · exact Submonoid.subset_closure ⟨D, h D hD w012884, rfl⟩

theorem w418672.w337548 {E E' : List X.IdealSheafData}
    (h : {D : X.IdealSheafData | D ∈ E ∧ D ≠ ⊤} = {D : X.IdealSheafData | D ∈ E' ∧ D ≠ ⊤})
    {M : X.IdealSheafData} {x : ↥X} (hM : w418672 E M x) :
    w418672 E' M x :=
  hM.mono fun D hD w713276 => (((Set.ext_iff.mp h) D).mp ⟨hD, w713276⟩).1

theorem w418672.w945089 {E E' : List X.IdealSheafData}
    (h : w933046.w189128 E E') {M : X.IdealSheafData} {x : ↥X}
    (hM : w418672 E M x) :
    w418672 E' M x :=
  hM.w337548 h.w648915

theorem w810642 {E E' : List X.IdealSheafData}
    (h : w933046.w189128 E E') (M : X.IdealSheafData) (x : ↥X) :
    w418672 E M x ↔ w418672 E' M x :=
  ⟨fun hM => hM.w945089 h, fun hM => hM.w945089 h.symm⟩

theorem w004460 (hG : w565862.{u})
    (T : w933046.{u}) (hT : w006461 T)
    (E' : List T.scheme.IdealSheafData)
    (hE : w933046.w189128 T.boundary E') :
    w006461 (T.w430183 E') :=
  { valid := hG.w719421 T hT.valid E' hE
    w901108 := fun x hx => (hT.w901108 x hx).w945089 hE }

theorem w418672.v663963 {Y : Scheme.{u}} (g : Y ⟶ X) (E : List X.IdealSheafData)
    (I : X.IdealSheafData) (y : ↥Y)
    (h : w418672 E I (g y)) :
    w418672 (E.map fun D => D.comap g) (I.comap g) y := by
  obtain ⟨U, hxU, hmem⟩ := (w246967 E I (g y)).mp h
  refine (w246967 (E.map fun D => D.comap g) (I.comap g) y).mpr
    ⟨g ⁻¹ᵁ U, hxU, ?_⟩
  have hcomp : ∀ (Z W : Scheme.{u}) (a : Z ⟶ W) (b : W ⟶ X) (A : X.IdealSheafData),
      (A.comap b).comap a = A.comap (a ≫ b) := by
    intro Z W a b A
    simp [Scheme.IdealSheafData.comap_comp]
  have key : ∀ A : X.IdealSheafData,
      (A.comap g).comap (g ⁻¹ᵁ U).ι = (A.comap U.ι).comap (morphismRestrict g U) := by
    intro A
    simp only [hcomp]
    simp [morphismRestrict_ι]
  rw [key]
  refine w156661 (morphismRestrict g U) _ _ ?_ hmem
  rintro A ⟨D, hD, rfl⟩
  exact ⟨D.comap g, List.mem_map.mpr ⟨D, hD, rfl⟩, key D⟩

end w067216

end w947660

end
