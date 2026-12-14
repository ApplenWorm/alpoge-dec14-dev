import Mathlib
import R.M92452
import R.M94334
import R.M66304
import R.M97060
import R.M29553
import R.M55916
import R.M04054
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

private theorem w116639 {A X : Scheme.{u}} (g : A ⟶ X)
    [IsClosedImmersion g] (I : X.IdealSheafData) (hI : I = g.ker) :
    ∃ φ : I.subscheme ⟶ A, IsIso φ ∧ I.subschemeι = φ ≫ g := by
  subst hI
  have : Mono g := inferInstance
  have : Mono (Scheme.Hom.ker g).subschemeι := inferInstance
  have h1 : Scheme.Hom.ker g ≤ Scheme.Hom.ker (Scheme.Hom.ker g).subschemeι :=
    le_of_eq (Scheme.IdealSheafData.ker_subschemeι _).symm
  have h2 : Scheme.Hom.ker (Scheme.Hom.ker g).subschemeι ≤ Scheme.Hom.ker g :=
    le_of_eq (Scheme.IdealSheafData.ker_subschemeι _)
  have hφ : IsClosedImmersion.lift g (Scheme.Hom.ker g).subschemeι h1 ≫ g
      = (Scheme.Hom.ker g).subschemeι := by simp
  have hψ : IsClosedImmersion.lift (Scheme.Hom.ker g).subschemeι g h2
      ≫ (Scheme.Hom.ker g).subschemeι = g := by simp
  refine ⟨IsClosedImmersion.lift g (Scheme.Hom.ker g).subschemeι h1,
    ⟨⟨IsClosedImmersion.lift (Scheme.Hom.ker g).subschemeι g h2, ?_, ?_⟩⟩, hφ.symm⟩
  · rw [← cancel_mono (Scheme.Hom.ker g).subschemeι, Category.assoc, hψ, hφ, Category.id_comp]
  · rw [← cancel_mono g, Category.assoc, hφ, hψ, Category.id_comp]

private theorem w926049 {X Y : Scheme.{u}} (e : X ≅ Y) (x : X) :
    e.inv.base (e.hom.base x) = x := by
  simp

private theorem w747475 {X Y : Scheme.{u}} (e : X ≅ Y) (y : Y) :
    e.hom.base (e.inv.base y) = y := by
  simp

private theorem w768243 {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) :
    IsIso (e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl) := by
  have h1 : U ≤ (Opens.map e.inv.base).obj ((Opens.map e.hom.base).obj U) := by
    intro y hy
    show e.hom.base (e.inv.base y) ∈ U
    rw [w747475 e y]
    exact hy
  refine ⟨e.inv.resLE ((Opens.map e.hom.base).obj U) U h1, ?_, ?_⟩
  · rw [← cancel_mono (Scheme.Opens.ι ((Opens.map e.hom.base).obj U)), Category.assoc,
      Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc,
      e.hom_inv_id, Category.comp_id, Category.id_comp]
  · rw [← cancel_mono (Scheme.Opens.ι U), Category.assoc,
      Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc,
      e.inv_hom_id, Category.comp_id, Category.id_comp]

theorem w067517 {X Y : Scheme.{u}} (e : X ≅ Y) (J : Y.IdealSheafData) (n : ℕ) :
    w185976 (J.comap e.hom) n = ⇑e.hom.base ⁻¹' w185976 J n := by
  have w513829 : (J.comap e.hom).comap e.inv = J := by
    rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id, Scheme.IdealSheafData.comap_id]
  ext x
  have h1 := w924105 e.hom J x
  have h2 := w924105 e.inv (J.comap e.hom) (e.hom.base x)
  rw [w926049 e x, w513829] at h2
  simp only [Set.mem_preimage, w995370]
  exact ⟨fun hm => le_trans hm h2, fun hm => le_trans hm h1⟩

theorem w524906 {X X₁ Y : Scheme.{u}} (π : X₁ ⟶ X) (e : X ≅ Y)
    (Z D : Y.IdealSheafData) :
    w138317 (π ≫ e.hom) Z D = w138317 π (Z.comap e.hom) (D.comap e.hom) := by
  have w512847 : Z.comap (π ≫ e.hom) = (Z.comap e.hom).comap π := by
    rw [Scheme.IdealSheafData.comap_comp]
  have hD : D.comap (π ≫ e.hom) = (D.comap e.hom).comap π := by
    rw [Scheme.IdealSheafData.comap_comp]
  rw [w213005, w213005, w946048,
    w946048, w195687, w195687, w512847, hD]

theorem w167032 {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) (Z : Y.IdealSheafData)
    (h : AlgebraicGeometry.Smooth (Z.subschemeι ≫ q)) :
    AlgebraicGeometry.Smooth ((Z.comap e.hom).subschemeι ≫ e.hom ≫ q) := by
  have hsq : Limits.pullback.fst e.hom Z.subschemeι =
      Limits.pullback.snd e.hom Z.subschemeι ≫ Z.subschemeι ≫ e.inv := by
    rw [← Category.assoc, ← Limits.pullback.condition, Category.assoc, e.hom_inv_id,
      Category.comp_id]
  have hsnd : IsIso (Limits.pullback.snd e.hom Z.subschemeι) := inferInstance
  have hci : IsClosedImmersion (Limits.pullback.fst e.hom Z.subschemeι) := by
    rw [hsq]; infer_instance
  obtain ⟨φ, hφ, hcomm⟩ :=
    w116639 (Limits.pullback.fst e.hom Z.subschemeι)
      (Z.comap e.hom) rfl
  have := hφ
  have w009678 : (Z.comap e.hom).subschemeι ≫ e.hom =
      (φ ≫ Limits.pullback.snd e.hom Z.subschemeι) ≫ Z.subschemeι := by
    rw [hcomm, Category.assoc, Category.assoc, Limits.pullback.condition]
  rw [← Category.assoc, w009678, Category.assoc]
  have : IsIso (φ ≫ Limits.pullback.snd e.hom Z.subschemeι) := inferInstance
  have : AlgebraicGeometry.Smooth (Z.subschemeι ≫ q) := h
  infer_instance

theorem w581809 {X Y : Scheme.{u}} (f : X ⟶ Y) (J : Y.IdealSheafData) (U : Y.Opens) :
    w360251 (J.comap f) ((Opens.map f.base).obj U) =
      (w360251 J U).comap (f.resLE U ((Opens.map f.base).obj U) le_rfl) := by
  rw [w830706, w830706, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, Scheme.Hom.resLE_comp_ι]

private theorem w961902 {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) {U : Y.Opens} {m : ℕ}
    (c : w624375 q U m) :
    (e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl ≫ c.map) ≫ w382548 k m =
      Scheme.Opens.ι ((Opens.map e.hom.base).obj U) ≫ (e.hom ≫ q) := by
  rw [Category.assoc, c.w876678, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc]

private theorem w437055 {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) {U : Y.Opens} {m : ℕ}
    (c : w624375 q U m) :
    AlgebraicGeometry.Etale
      (e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl ≫ c.map) := by
  have : IsIso (e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl) := w768243 e U
  have : AlgebraicGeometry.Etale (e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl) :=
    inferInstance
  have : AlgebraicGeometry.Etale c.map := c.w790410
  infer_instance

def w624375.v412612 {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) {U : Y.Opens} {m : ℕ}
    (c : w624375 q U m) : w624375 (e.hom ≫ q) ((Opens.map e.hom.base).obj U) m where
  map := e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl ≫ c.map
  w876678 := w961902 q e c
  w790410 := w437055 q e c

theorem w624375.w501692 {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) {U : Y.Opens} {m : ℕ}
    (c : w624375 q U m) (S : Finset (Fin m)) :
    (w624375.v412612 q e c).w230504 S =
      (c.w230504 S).comap (e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl) := by
  rw [w624375.w165618, w624375.w165618]
  show (w774289 k m S).comap
      (e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl ≫ c.map) = _
  rw [Scheme.IdealSheafData.comap_comp]

theorem w242422 {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) (Z : Y.IdealSheafData)
    (F : List Y.IdealSheafData) (h : w537593 q Z F) :
    w537593 (e.hom ≫ q) (Z.comap e.hom) (F.map (fun D => D.comap e.hom)) := by
  unfold w537593 at h ⊢
  intro x hx
  have hx1 : x ∈ w185976 (Z.comap e.hom) 1 := (w344998 _ _).2 hx
  rw [w067517 e Z 1] at hx1
  have hx' : e.hom.base x ∈ Z.support := (w344998 _ _).1 hx1
  obtain ⟨U, hU, m, c, a, S, h1, h2, h3, h4⟩ := h (e.hom.base x) hx'
  refine ⟨(Opens.map e.hom.base).obj U, hU, m, w624375.v412612 q e c, a, S, ?_, ?_, ?_, ?_⟩
  · simpa using h1
  · intro i hi hai
    have hi' : i < F.length := by simpa using hi
    have w428092 : (List.map (fun D => D.comap e.hom) F)[i] = (F[i]'hi').comap e.hom := by
      simp
    rw [w428092, w581809, h2 i hi' hai]
    exact Scheme.IdealSheafData.comap_top _
  · intro i hi t hai
    have hi' : i < F.length := by simpa using hi
    have w428092 : (List.map (fun D => D.comap e.hom) F)[i] = (F[i]'hi').comap e.hom := by
      simp
    rw [w428092, w581809, h3 i hi' t hai, w624375.w501692]
  · rw [w581809, h4, w624375.w501692]

theorem w137122 : w863653.{u} where
  w193103 := fun e J n => w067517 e J n
  w462677 := fun q e Z F h => w242422 q e Z F h
  w056002 := fun q e Z h => w167032 q e Z h
  w503017 := fun π e Z D => w524906 π e Z D

end w947660

end
