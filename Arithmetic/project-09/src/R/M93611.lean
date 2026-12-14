import Mathlib
import R.M92452
import R.M97060
import R.M29553
import R.M17658
import R.M44920
import R.M47355
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

private theorem w230101 {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) :
    IsIso (e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl) := by
  rw [Scheme.Hom.resLE_eq_morphismRestrict]
  infer_instance

def w991968 {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) :
    Scheme.Opens.toScheme ((Opens.map e.hom.base).obj U) ≅ Scheme.Opens.toScheme U :=
  letI := w230101 e U
  asIso (e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl)

@[simp]
theorem w631878 {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) :
    (w991968 e U).hom = e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl :=
  rfl

def w735904 : Prop :=
  ∀ (k : Type u) [Field k] (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k))
      (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W) (Z : W.IdealSheafData)
      (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
      (w061485 : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
      (H : ∀ (z : ↥W) (hz : z ∈ Z.support), (U z hz).toScheme.IdealSheafData)
      (_hH : ∀ (z : ↥W) (hz : z ∈ Z.support),
        w208929 ((U z hz).ι ≫ p) (H z hz))
      (w202436 : ∀ (z : ↥W) (hz : z ∈ Z.support),
        ((N.comap (U z hz).ι).support : Set ↥(U z hz).toScheme) ⊆
          ((H z hz).support : Set ↥(U z hz).toScheme))
      (w241201 : ∀ (z : ↥W) (hz : z ∈ Z.support),
        ((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme) ⊆
          ((H z hz).support : Set ↥(U z hz).toScheme))
      (J : ∀ (z : ↥W) (hz : z ∈ Z.support), Option (H z hz).subscheme.IdealSheafData)
      (w033807 : ∀ (z : ↥W) (hz : z ∈ Z.support), J z hz = Option.none →
        IsOpen (⇑(H z hz).subschemeι.base ⁻¹'
          ((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme)))
      (w769060 : ∀ (z : ↥W) (hz : z ∈ Z.support) (w094256 : (H z hz).subscheme.IdealSheafData),
        J z hz = Option.some w094256 → w378854 w094256)
      (w677193 : ∀ (z : ↥W) (hz : z ∈ Z.support) (w094256 : (H z hz).subscheme.IdealSheafData),
        J z hz = Option.some w094256 →
          ∀ x : ↥(H z hz).subscheme,
            ((H z hz).subschemeι ≫ (U z hz).ι).base x ∉ Mem →
              ∃ V : (H z hz).subscheme.Opens, x ∈ V ∧
                w094256.comap V.ι = ((N.comap (U z hz).ι).comap (H z hz).subschemeι).comap V.ι)
      (w263298 : ∀ (z : ↥W) (hz : z ∈ Z.support) (w094256 : (H z hz).subscheme.IdealSheafData),
        J z hz = Option.some w094256 →
          w515323 (H z hz).subscheme ((H z hz).subschemeι ≫ (U z hz).ι ≫ p) w094256 μ
            (⇑((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem)
            ((Z.comap (U z hz).ι).comap (H z hz).subschemeι))
      (w619368 : ∀ (z : ↥W) (hz : z ∈ Z.support) (w094256 : (H z hz).subscheme.IdealSheafData),
        J z hz = Option.some w094256 →
          ∀ (X : Scheme.{u}) (f : X ≅ (H z hz).subscheme),
            w515323 X (f.hom ≫ (H z hz).subschemeι ≫ (U z hz).ι ≫ p) (w094256.comap f.hom) μ
              (⇑f.hom.base ⁻¹' (⇑((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem))
              (((Z.comap (U z hz).ι).comap (H z hz).subschemeι).comap f.hom))
      (W' : Scheme.{u}) (e : W' ≅ W),
    w082766 W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom)

private theorem w134281 {X Y : Scheme.{u}} (e : X ≅ Y) (Z : Y.IdealSheafData) :
    ((Z.comap e.hom).support : Set ↥X) = ⇑e.hom.base ⁻¹' (Z.support : Set ↥Y) := by
  ext x
  simp

private theorem w451923 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (S : Set ↥C) :
    ⇑f.base ⁻¹' (⇑g.base ⁻¹' S) = ⇑(f ≫ g).base ⁻¹' S := by
  ext x
  simp

private theorem w424245 {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) :
    (w991968 e U).hom ≫ U.ι = Scheme.Opens.ι ((Opens.map e.hom.base).obj U) ≫ e.hom := by
  rw [w631878, Scheme.Hom.resLE_comp_ι]

private theorem w035176 {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) (U : Y.Opens) :
    (w991968 e U).hom ≫ (U.ι ≫ q) =
      Scheme.Opens.ι ((Opens.map e.hom.base).obj U) ≫ (e.hom ≫ q) := by
  rw [← Category.assoc, w424245, Category.assoc]

private theorem w593232 {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) (I : Y.IdealSheafData) :
    (I.comap U.ι).comap (w991968 e U).hom =
      (I.comap e.hom).comap (Scheme.Opens.ι ((Opens.map e.hom.base).obj U)) := by
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, w424245]

private theorem w673719 {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) (Mem : Set ↥Y) :
    ⇑(w991968 e U).hom.base ⁻¹' (⇑U.ι.base ⁻¹' Mem) =
      ⇑(Scheme.Opens.ι ((Opens.map e.hom.base).obj U)).base ⁻¹' (⇑e.hom.base ⁻¹' Mem) := by
  rw [w451923, w451923, w424245]

private theorem w029285 {k : Type u} [Field k] {W : Scheme.{u}}
    {p p' : W ⟶ Spec (CommRingCat.of k)} {I I' : W.IdealSheafData} {m : ℕ}
    {Mem w149007 : Set ↥W} {Z Z' : W.IdealSheafData} (hp : p = p') (hI : I = I')
    (w326255 : Mem = w149007) (w512847 : Z = Z') (h : w515323 W p I m Mem Z) :
    w515323 W p' I' m w149007 Z' := by
  subst hp
  subst hI
  subst w326255
  subst w512847
  exact h

private theorem w449827 {k : Type u} [Field k] {W : Scheme.{u}}
    {p p' : W ⟶ Spec (CommRingCat.of k)} {N N' : W.IdealSheafData} {μ : ℕ}
    {Mem w149007 : Set ↥W} {Z Z' : W.IdealSheafData} (hp : p = p') (hN : N = N')
    (w326255 : Mem = w149007) (w512847 : Z = Z') (h : w082766 W p N μ Mem Z) :
    w082766 W p' N' μ w149007 Z' := by
  subst hp
  subst hN
  subst w326255
  subst w512847
  exact h

private theorem w144264 {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (h : (Z.support : Set ↥W) ⊆ Mem) (W' : Scheme.{u}) (e : W' ≅ W) :
    w515323 W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) := by
  refine w515323.w386966 ?_
  rw [w134281 e Z]
  exact Set.preimage_mono h

private theorem w974016 {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (hm : 2 ≤ m) (W' : Scheme.{u}) (e : W' ≅ W) :
    w515323 W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  w515323.w865349 hm

private theorem w293235 {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (M N : W.IdealSheafData) (μ : ℕ) (hI : I = M * N)
    (hM : (M.support : Set ↥W) ⊆ Mem) (w952903 : m ≤ μ)
    (w512847 : (Z.support : Set ↥W) ⊆ w185976 N μ) (w433745 : w082766 W p N μ Mem Z)
    (ih : ∀ (W' : Scheme.{u}) (e : W' ≅ W),
      w082766 W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom))
    (W' : Scheme.{u}) (e : W' ≅ W) :
    w515323 W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) := by
  refine w515323.w276122 (M.comap e.hom) (N.comap e.hom) μ ?_ ?_ w952903 ?_ (ih W' e)
  · rw [hI, Scheme.IdealSheafData.w918994]
  · rw [w134281 e M]
    exact Set.preimage_mono hM
  · rw [w134281 e Z, w067517 e N μ]
    exact Set.preimage_mono w512847

private theorem w857477 {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
    (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
    (w433745 : ∀ (z : ↥W) (hz : z ∈ Z.support),
      w515323 (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
        (⇑(U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι))
    (ih : ∀ (z : ↥W) (hz : z ∈ Z.support) (X : Scheme.{u}) (f : X ≅ (U z hz).toScheme),
      w515323 X (f.hom ≫ ((U z hz).ι ≫ p)) ((I.comap (U z hz).ι).comap f.hom) m
        (⇑f.hom.base ⁻¹' (⇑(U z hz).ι.base ⁻¹' Mem)) ((Z.comap (U z hz).ι).comap f.hom))
    (W' : Scheme.{u}) (e : W' ≅ W) :
    w515323 W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) := by
  refine w515323.localize
    (fun z' hz' =>
      (Opens.map e.hom.base).obj
        (U (e.hom.base z') (by rwa [Scheme.IdealSheafData.w987728] at hz')))
    (fun z' hz' => ?_) ?_
  · exact hU (e.hom.base z') (by rwa [Scheme.IdealSheafData.w987728] at hz')
  · intro z' hz'
    have hz : e.hom.base z' ∈ Z.support := by
      rwa [Scheme.IdealSheafData.w987728] at hz'
    exact w029285 (w035176 p e (U (e.hom.base z') hz))
      (w593232 e (U (e.hom.base z') hz) I)
      (w673719 e (U (e.hom.base z') hz) Mem)
      (w593232 e (U (e.hom.base z') hz) Z)
      (ih (e.hom.base z') hz _ (w991968 e (U (e.hom.base z') hz)))

private theorem w981480 {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (h : (Z.support : Set ↥W) ⊆ Mem) (W' : Scheme.{u}) (e : W' ≅ W) :
    w082766 W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) := by
  refine w082766.w386966 ?_
  rw [w134281 e Z]
  exact Set.preimage_mono h

private theorem w896795 {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (w952903 : 2 ≤ μ) (W' : Scheme.{u}) (e : W' ≅ W) :
    w082766 W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  w082766.w865349 w952903

private theorem w946446 {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
    (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
    (w433745 : ∀ (z : ↥W) (hz : z ∈ Z.support),
      w082766 (U z hz).toScheme ((U z hz).ι ≫ p) (N.comap (U z hz).ι) μ
        (⇑(U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι))
    (ih : ∀ (z : ↥W) (hz : z ∈ Z.support) (X : Scheme.{u}) (f : X ≅ (U z hz).toScheme),
      w082766 X (f.hom ≫ ((U z hz).ι ≫ p)) ((N.comap (U z hz).ι).comap f.hom) μ
        (⇑f.hom.base ⁻¹' (⇑(U z hz).ι.base ⁻¹' Mem)) ((Z.comap (U z hz).ι).comap f.hom))
    (W' : Scheme.{u}) (e : W' ≅ W) :
    w082766 W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) := by
  refine w082766.v492451
    (fun z' hz' =>
      (Opens.map e.hom.base).obj
        (U (e.hom.base z') (by rwa [Scheme.IdealSheafData.w987728] at hz')))
    (fun z' hz' => ?_) ?_
  · exact hU (e.hom.base z') (by rwa [Scheme.IdealSheafData.w987728] at hz')
  · intro z' hz'
    have hz : e.hom.base z' ∈ Z.support := by
      rwa [Scheme.IdealSheafData.w987728] at hz'
    exact w449827 (w035176 p e (U (e.hom.base z') hz))
      (w593232 e (U (e.hom.base z') hz) N)
      (w673719 e (U (e.hom.base z') hz) Mem)
      (w593232 e (U (e.hom.base z') hz) Z)
      (ih (e.hom.base z') hz _ (w991968 e (U (e.hom.base z') hz)))

private theorem w374664 (hT : w735904.{u}) {k : Type u} [Field k]
    (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData)
    (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
    (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
    (H : ∀ (z : ↥W) (hz : z ∈ Z.support), (U z hz).toScheme.IdealSheafData)
    (hH : ∀ (z : ↥W) (hz : z ∈ Z.support), w208929 ((U z hz).ι ≫ p) (H z hz))
    (w055025 : ∀ (z : ↥W) (hz : z ∈ Z.support),
      ((N.comap (U z hz).ι).support : Set ↥(U z hz).toScheme) ⊆
        ((H z hz).support : Set ↥(U z hz).toScheme))
    (w208075 : ∀ (z : ↥W) (hz : z ∈ Z.support),
      ((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme) ⊆
        ((H z hz).support : Set ↥(U z hz).toScheme))
    (J : ∀ (z : ↥W) (hz : z ∈ Z.support), Option (H z hz).subscheme.IdealSheafData)
    (w979399 : ∀ (z : ↥W) (hz : z ∈ Z.support), J z hz = Option.none →
      IsOpen (⇑(H z hz).subschemeι.base ⁻¹'
        ((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme)))
    (w948225 : ∀ (z : ↥W) (hz : z ∈ Z.support) (w094256 : (H z hz).subscheme.IdealSheafData),
      J z hz = Option.some w094256 → w378854 w094256)
    (w218904 : ∀ (z : ↥W) (hz : z ∈ Z.support) (w094256 : (H z hz).subscheme.IdealSheafData),
      J z hz = Option.some w094256 →
        ∀ x : ↥(H z hz).subscheme,
          ((H z hz).subschemeι ≫ (U z hz).ι).base x ∉ Mem →
            ∃ V : (H z hz).subscheme.Opens, x ∈ V ∧
              w094256.comap V.ι = ((N.comap (U z hz).ι).comap (H z hz).subschemeι).comap V.ι)
    (w396427 : ∀ (z : ↥W) (hz : z ∈ Z.support) (w094256 : (H z hz).subscheme.IdealSheafData),
      J z hz = Option.some w094256 →
        w515323 (H z hz).subscheme ((H z hz).subschemeι ≫ (U z hz).ι ≫ p) w094256 μ
          (⇑((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem)
          ((Z.comap (U z hz).ι).comap (H z hz).subschemeι))
    (ih : ∀ (z : ↥W) (hz : z ∈ Z.support) (w094256 : (H z hz).subscheme.IdealSheafData),
      J z hz = Option.some w094256 →
        ∀ (X : Scheme.{u}) (f : X ≅ (H z hz).subscheme),
          w515323 X (f.hom ≫ (H z hz).subschemeι ≫ (U z hz).ι ≫ p) (w094256.comap f.hom) μ
            (⇑f.hom.base ⁻¹' (⇑((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem))
            (((Z.comap (U z hz).ι).comap (H z hz).subschemeι).comap f.hom))
    (W' : Scheme.{u}) (e : W' ≅ W) :
    w082766 W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  hT k W p N μ Mem Z U hU H hH w055025 w208075 J w979399 w948225 w218904 w396427 ih W' e

private theorem w924228 (hT : w735904.{u}) {k : Type u} [Field k]
    (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ)
    (Mem : Set ↥W) (Z : W.IdealSheafData) (h : w515323 W p I m Mem Z) :
    ∀ (W' : Scheme.{u}) (e : W' ≅ W),
      w515323 W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  @w515323.rec k _
    (fun W p I m Mem Z _ => ∀ (W' : Scheme.{u}) (e : W' ≅ W),
      w515323 W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom))
    (fun W p N μ Mem Z _ => ∀ (W' : Scheme.{u}) (e : W' ≅ W),
      w082766 W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom))
    (fun {W p I m Mem Z} h => w144264 W p I m Mem Z h)
    (fun {W p I m Mem Z} hm => w974016 W p I m Mem Z hm)
    (fun {W p I m Mem Z} M N μ hI hM w952903 w512847 w632393 w595052 =>
      w293235 W p I m Mem Z M N μ hI hM w952903 w512847 w632393 w595052)
    (fun {W p I m Mem Z} U hU w632393 w595052 =>
      w857477 W p I m Mem Z U hU w632393 w595052)
    (fun {W p N μ Mem Z} h => w981480 W p N μ Mem Z h)
    (fun {W p N μ Mem Z} w952903 => w896795 W p N μ Mem Z w952903)
    (fun {W p N μ Mem Z} U hU w632393 w595052 =>
      w946446 W p N μ Mem Z U hU w632393 w595052)
    (fun {W p N μ Mem Z} U hU H hH w055025 w208075 J w979399 w948225 w218904 w396427 w595052 =>
      w374664 hT W p N μ Mem Z U hU H hH w055025 w208075 J w979399 w948225 w218904
        w396427 w595052)
    W p I m Mem Z h

private theorem w559701 (hT : w735904.{u}) {k : Type u} [Field k]
    (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ)
    (Mem : Set ↥W) (Z : W.IdealSheafData) (h : w082766 W p N μ Mem Z) :
    ∀ (W' : Scheme.{u}) (e : W' ≅ W),
      w082766 W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  @w082766.rec k _
    (fun W p I m Mem Z _ => ∀ (W' : Scheme.{u}) (e : W' ≅ W),
      w515323 W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom))
    (fun W p N μ Mem Z _ => ∀ (W' : Scheme.{u}) (e : W' ≅ W),
      w082766 W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom))
    (fun {W p I m Mem Z} h => w144264 W p I m Mem Z h)
    (fun {W p I m Mem Z} hm => w974016 W p I m Mem Z hm)
    (fun {W p I m Mem Z} M N μ hI hM w952903 w512847 w632393 w595052 =>
      w293235 W p I m Mem Z M N μ hI hM w952903 w512847 w632393 w595052)
    (fun {W p I m Mem Z} U hU w632393 w595052 =>
      w857477 W p I m Mem Z U hU w632393 w595052)
    (fun {W p N μ Mem Z} h => w981480 W p N μ Mem Z h)
    (fun {W p N μ Mem Z} w952903 => w896795 W p N μ Mem Z w952903)
    (fun {W p N μ Mem Z} U hU w632393 w595052 =>
      w946446 W p N μ Mem Z U hU w632393 w595052)
    (fun {W p N μ Mem Z} U hU H hH w055025 w208075 J w979399 w948225 w218904 w396427 w595052 =>
      w374664 hT W p N μ Mem Z U hU H hH w055025 w208075 J w979399 w948225 w218904
        w396427 w595052)
    W p N μ Mem Z h

theorem w515323.w619923 (hT : w735904.{u}) {k : Type u} [Field k]
    {W W' : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (e : W' ≅ W) (h : w515323 W p I m Mem Z) :
    w515323 W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  w924228 hT W p I m Mem Z h W' e

theorem w082766.w619923 (hT : w735904.{u}) {k : Type u} [Field k]
    {W W' : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (e : W' ≅ W) (h : w082766 W p N μ Mem Z) :
    w082766 W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  w559701 hT W p N μ Mem Z h W' e

theorem w515323.w593881 (hT : w735904.{u}) {k : Type u} [Field k]
    {W W' : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {p' : W' ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (e : W' ≅ W) (hp : p' = e.hom ≫ p)
    (h : w515323 W p I m Mem Z) :
    w515323 W' p' (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) := by
  subst hp
  exact w515323.w619923 hT e h

theorem w082766.w593881 (hT : w735904.{u}) {k : Type u} [Field k]
    {W W' : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {p' : W' ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (e : W' ≅ W) (hp : p' = e.hom ≫ p)
    (h : w082766 W p N μ Mem Z) :
    w082766 W' p' (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) := by
  subst hp
  exact w082766.w619923 hT e h

end w947660

end
