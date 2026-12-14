import Mathlib
import R.M61719
import R.M78032
import R.M88987
import R.M04054
import R.M19847
import R.M99152
import R.M95276
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace w947660

namespace w389887

private noncomputable def w429037 {X : Scheme.{u}} (s : w389887 X)
    (t₁ t₂ : w389887 (s.obj s.length))
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (j i : ℕ) (hij : i = s.length + j) (hj : 0 < j) (hjl : j ≤ t₁.length) :
    (s.v986445 t₁).obj i ≅ (s.v986445 t₂).obj i :=
  eqToIso (w617938 s t₁ hj hij) ≪≫ e j hjl ≪≫
    (eqToIso (w617938 s t₂ hj hij)).symm

private theorem w621207 {X : Scheme.{u}} (s : w389887 X)
    (t₁ t₂ : w389887 (s.obj s.length))
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (j i : ℕ) (hij : i = s.length + j) (hj : 0 < j) (hjl : j ≤ t₁.length) :
    (w429037 s t₁ t₂ e j i hij hj hjl).hom =
      eqToHom (w617938 s t₁ hj hij) ≫ (e j hjl).hom ≫
        eqToHom (w617938 s t₂ hj hij).symm := rfl

private theorem w030049 {X : Scheme.{u}} (s : w389887 X)
    (t₁ t₂ : w389887 (s.obj s.length))
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (j j' i : ℕ) (h : j = j')
    (hij : i = s.length + j) (hj : 0 < j) (hjl : j ≤ t₁.length)
    (hij' : i = s.length + j') (hj' : 0 < j') (w598857 : j' ≤ t₁.length) :
    w429037 s t₁ t₂ e j i hij hj hjl = w429037 s t₁ t₂ e j' i hij' hj' w598857 := by
  subst h
  rfl

private noncomputable def w718407 {X : Scheme.{u}} (s : w389887 X)
    (t₁ t₂ : w389887 (s.obj s.length))
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (i : ℕ) (hi : i ≤ s.length + t₁.length) :
    (s.v986445 t₁).obj i ≅ (s.v986445 t₂).obj i :=
  if h : i ≤ s.length then
    eqToIso ((w010241 s t₁ h).trans (w010241 s t₂ h).symm)
  else
    w429037 s t₁ t₂ e (i - s.length) i (by omega) (by omega) (by omega)

private theorem w877854 {X : Scheme.{u}} (s : w389887 X)
    (t₁ t₂ : w389887 (s.obj s.length))
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (i : ℕ) (h : i ≤ s.length) (hi : i ≤ s.length + t₁.length) :
    (w718407 s t₁ t₂ e i hi).hom =
      eqToHom ((w010241 s t₁ h).trans (w010241 s t₂ h).symm) := by
  unfold w718407
  simp only [dif_pos h, eqToIso.hom]

private theorem w083293 {X : Scheme.{u}} (s : w389887 X)
    (t₁ t₂ : w389887 (s.obj s.length))
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (i j : ℕ) (hij : i = s.length + j) (hj : 0 < j) (hjl : j ≤ t₁.length)
    (hi : i ≤ s.length + t₁.length) :
    w718407 s t₁ t₂ e i hi = w429037 s t₁ t₂ e j i hij hj hjl := by
  have w713276 : ¬ i ≤ s.length := by omega
  unfold w718407
  rw [dif_neg w713276]
  exact w030049 s t₁ t₂ e (i - s.length) j i (by omega) (by omega) (by omega)
    (by omega) hij hj hjl

theorem w709582 {X : Scheme.{u}} (s : w389887 X)
    (t₁ t₂ : w389887 (s.obj s.length)) (hlen : t₁.length = t₂.length)
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (w579418 : (e 0 (Nat.zero_le _)).hom ≫ t₂.isoZero.hom = t₁.isoZero.hom)
    (w428092 : ∀ (i : ℕ) (hi : i < t₁.length),
      (e (i + 1) hi).hom ≫ t₂.map i = t₁.map i ≫ (e i hi.le).hom)
    (w221870 : ∀ (i : ℕ) (hi : i < t₁.length),
      (t₂.center i).comap (e i hi.le).hom = t₁.center i) :
    (s.v986445 t₁).v751272.v472058 (s.v986445 t₂).v751272 := by
  have w979851 : (s.v986445 t₁).length = (s.v986445 t₂).length := by
    rw [w811290, w811290, hlen]
  refine w947526 (s.v986445 t₁) (s.v986445 t₂) w979851
    (fun i hi => w718407 s t₁ t₂ e i (hi.trans_eq (w811290 s t₁))) ?_ ?_ ?_
  · simp only [w877854 s t₁ t₂ e 0 (Nat.zero_le s.length), w282334,
      eqToHom_trans_assoc]
  · intro i hi
    have hi' : i < s.length + t₁.length := hi.trans_eq (w811290 s t₁)
    rcases lt_trichotomy i s.length with hlt | heq | hgt
    · have h1 : i + 1 ≤ s.length := by omega
      simp only [w877854 s t₁ t₂        e (i + 1) h1, w877854 s t₁ t₂ e i hlt.le,
        w048433 s t₂ hlt, w048433       s t₁ hlt,
        Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    · subst heq
      have w945813 : 0 < t₁.length := by omega
      have w174121 : 1 ≤ t₁.length := by omega
      have hm0 : (e 1 w174121).hom ≫ t₂.map 0 = t₁.map 0 ≫ (e 0 (Nat.zero_le _)).hom :=
        w428092 0 w945813
      simp only [w083293 s t₁ t₂ e (s.length + 1) 1 rfl Nat.one_pos w174121, w621207,
        w877854 s t₁ t₂ e s.length le_rfl, w078445,
        Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [reassoc_of% hm0, reassoc_of% w579418]
    · have hj1 : 0 < i - s.length := by omega
      have hj2 : i - s.length ≤ t₁.length := by omega
      have w300777 : i - s.length < t₁.length := by omega
      simp only [w083293 s t₁ t₂ e (i    + 1) (i - s.length + 1) (by omega) (by omega) (by omega),
        w083293 s t₁ t₂ e i (i - s.length) (by omega) hj1 hj2, w621207,
        w971771 s t₂ hgt, w971771        s t₁ hgt,
        Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [reassoc_of% (w428092 (i - s.length) w300777)]
  · intro i hi
    have hi' : i < s.length + t₁.length := hi.trans_eq (w811290 s t₁)
    rcases lt_trichotomy i s.length with hlt | heq | hgt
    · simp only [w877854 s t₁ t₂ e i hlt.le, w568014 s t₂ hlt,
        w568014 s t₁ hlt, ← Scheme.IdealSheafData.comap_comp, eqToHom_trans]
    · subst heq
      have w945813 : 0 < t₁.length := by omega
      have hz2 : t₁.isoZero.inv ≫ (e 0 (Nat.zero_le _)).hom = t₂.isoZero.inv := by
        rw [Iso.inv_comp_eq, ← w579418, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      simp only [w877854 s t₁ t₂ e s.length le_rfl, w552463,
        ← Scheme.IdealSheafData.comap_comp, eqToHom_trans_assoc]
      rw [← w221870 0 w945813]
      simp only [← Scheme.IdealSheafData.comap_comp, Category.assoc, hz2]
    · have hj1 : 0 < i - s.length := by omega
      have hj2 : i - s.length ≤ t₁.length := by omega
      have w300777 : i - s.length < t₁.length := by omega
      simp only [w083293 s t₁ t₂ e i (i  - s.length) (by omega) hj1 hj2, w621207,
        w483132 s t₂ hgt, w483132        s t₁ hgt,
        ← Scheme.IdealSheafData.comap_comp,
        Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      rw [← w221870 (i - s.length) w300777]
      simp only [← Scheme.IdealSheafData.comap_comp]

theorem w146189 {X : Scheme.{u}} (s : w389887 X)
    (t₁ t₂ : w389887 (s.obj s.length)) (h : t₁.v751272.v472058 t₂.v751272) :
    (s.v986445 t₁).v751272.v472058 (s.v986445 t₂).v751272 := by
  obtain ⟨hlen, e, w579418, w428092, w221870⟩ := h
  have w239942 : t₁.v751272.length = t₁.length := w390034 t₁
  have w667311 : t₂.v751272.length = t₂.length := w390034 t₂
  refine w709582 s t₁ t₂ (by omega) (fun i hi => e i (by omega)) ?_ ?_ ?_
  · rw [← w635713 t₂, ← w635713 t₁]
    exact w579418
  · intro i hi
    rw [← w901122 t₂ i, ← w901122 t₁ i]
    exact w428092 i (by omega)
  · intro i hi
    rw [← w459070 t₂ i, ← w459070 t₁ i]
    exact w221870 i (by omega)

end w389887

namespace w519411

theorem w146189 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (S : w519411 p I m E)
    (T₁ T₂ : w519411 (S.proj S.length ≫ p) (S.ideal S.length) m (S.boundary S.length))
    (hinv : w863653.{u})
    (h : T₁.w134221.tow129261.v472058 T₂.w134221.tow129261) :
    ((S.v986445 T₁ hinv).w134221.tow129261).v472058
      ((S.v986445 T₂ hinv).w134221.tow129261) := by
  rw [w083339, w083339] at h
  have key := w389887.w146189 S.tow389887 T₁.tow389887
    T₂.tow389887 h
  rw [w083339, w083339, w186791,
    w186791]
  exact key

end w519411

end w947660
