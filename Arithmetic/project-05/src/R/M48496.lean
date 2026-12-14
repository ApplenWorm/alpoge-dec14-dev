import Mathlib
import R.M25534
import R.M61719
import R.M66304
import R.M97060
import R.M29553
import R.M18840
import R.M91027
import R.M53566
import R.M09352
import R.M44920
import R.M49707
import R.M05604
import R.M10244
import R.M51575
import R.M76172
import R.M87560
import R.M17238
import R.M01475
import R.M28606
import R.M88987
import R.M07460
import R.M49967
import R.M19847
import R.M99152
import R.M31313
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

namespace w027093

abbrev w448227 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (w838976 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w663906 hres hno T j hj (w411859 T) (w207566 T) s hpr).w817765
      T.w011900 T.ideal T.mult T.boundary) :
    T.v623521 :=
  ((w663906 hres hno T j hj (w411859 T) (w207566 T) s hpr).w796055
      T.w011900 T.ideal T.mult T.boundary w062960).w134221

abbrev w119922 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : w718279 (𝟙 T.scheme) (w411115 T j hj))
    (s : (w410139 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w389887.w705578 (w411115 T j hj) hb
        (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr)).w817765
      T.w011900 T.ideal T.mult T.boundary) :
    T.v623521 :=
  ((w389887.w705578 (w411115 T j hj) hb
        (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr)).w796055
      T.w011900 T.ideal T.mult T.boundary w062960).w134221

end w027093

structure w404000 (hres : w818840.{u})
    (hno : w662383.{u}) : Prop where
  w994863 :
    ∀ (T : w933046.{u}), T.v225906 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      IsOpen (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
        ((w027093.w411115 T j hj).support : Set ↥T.scheme))
  w863062 :
    ∀ (T : w933046.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
      (hj : j < T.boundary.length) (s : (w027093.w838976 T j hj).v623521)
      (hpr : (w519411.w673309 s).tow389887.w467916)
      (w062960 : (w027093.w663906 hres hno T j hj (w027093.w411859 T)
          (w027093.w207566 T) s hpr).w817765
            T.w011900 T.ideal T.mult T.boundary),
      AlgebraicGeometry.Scheme.Hom.ker
          (w027093.w217601 hres hno T j hj (w027093.w411859 T)
            (w027093.w207566 T) s hpr 0) =
        (T.boundary.get ⟨j, hj⟩).comap
          (w027093.w448227 hres hno T j hj s hpr w062960).isoZero.hom
  w384252 :
    ∀ (T : w933046.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
      (hj : j < T.boundary.length) (hb : w718279 (𝟙 T.scheme) (w027093.w411115 T j hj))
      (s : (w027093.w410139 T j hj).v623521)
      (hpr : (w519411.w673309 s).tow389887.w467916)
      (w062960 : (w389887.w705578 (w027093.w411115 T j hj) hb
          (w027093.w663906 hres hno T j hj (w027093.w006557 T j hj)
            (w027093.w969189 T j hj) s hpr)).w817765
            T.w011900 T.ideal T.mult T.boundary),
      AlgebraicGeometry.Scheme.Hom.ker
          (w027093.w217601 hres hno T j hj (w027093.w006557 T j hj)
            (w027093.w969189 T j hj) s hpr 0) =
        ((T.boundary.get ⟨j, hj⟩).comap
            (w027093.w119922 hres hno T j hj hb s hpr w062960).isoZero.hom).comap
          ((w027093.w119922 hres hno T j hj hb s hpr w062960).w058096 0)
  w718069 :
    ∀ (T : w933046.{u}), T.v225906 → ∀ (j : ℕ) (hj : j < T.boundary.length) (S : T.v623521),
      w208929 (S.w468724 0) ((T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom)
  w528682 :
    ∀ (T : w933046.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
      (hj : j < T.boundary.length) (s : (w027093.w838976 T j hj).v623521)
      (hpr : (w519411.w673309 s).tow389887.w467916)
      (w062960 : (w027093.w663906 hres hno T j hj (w027093.w411859 T)
          (w027093.w207566 T) s hpr).w817765
            T.w011900 T.ideal T.mult T.boundary),
      ∀ t < s.length,
        s.w157866 t ⊆
          ⇑(w027093.w217601 hres hno T j hj (w027093.w411859 T)
              (w027093.w207566 T) s hpr t) ⁻¹'
            ((w027093.w448227 hres hno T j hj s hpr w062960).w354560 j t)
  w555562 :
    ∀ (T : w933046.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
      (hj : j < T.boundary.length) (hb : w718279 (𝟙 T.scheme) (w027093.w411115 T j hj))
      (s : (w027093.w410139 T j hj).v623521)
      (hpr : (w519411.w673309 s).tow389887.w467916)
      (w062960 : (w389887.w705578 (w027093.w411115 T j hj) hb
          (w027093.w663906 hres hno T j hj (w027093.w006557 T j hj)
            (w027093.w969189 T j hj) s hpr)).w817765
            T.w011900 T.ideal T.mult T.boundary),
      ∀ t < s.length,
        s.w157866 t ⊆
          ⇑(w027093.w217601 hres hno T j hj (w027093.w006557 T j hj)
              (w027093.w969189 T j hj) s hpr t) ⁻¹'
            ((w027093.w119922 hres hno T j hj hb s hpr w062960).w354560 j (t + 1))
  one_le_mult : ∀ T : w933046.{u}, T.v225906 → 1 ≤ T.mult
  w347286 :
    ∀ (T : w933046.{u}) (hV : T.v225906), T.w498137 →
      T.w634298 hV.w921582 →
      ∀ (j : ℕ) (hj : j < T.boundary.length), w027093.w411115 T j hj = ⊤ →
        (w027093.w838976 T j hj).v225906 →
        ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (w027093.w838976 T j hj).v623521)
          (hpr : (w519411.w673309 s).tow389887.w467916)
          (w062960 : (w027093.w663906 hres hno T j hj (w027093.w411859 T)
              (w027093.w207566 T) s hpr).w817765
                T.w011900 T.ideal T.mult T.boundary),
        ∀ t ≤ s.length,
          w208929 ((w027093.w448227 hres hno T j hj s hpr w062960).w468724 t)
            (AlgebraicGeometry.Scheme.Hom.ker
              (w027093.w217601 hres hno T j hj (w027093.w411859 T)
                (w027093.w207566 T) s hpr t))
  w989109 :
    ∀ (T : w933046.{u}) (hV : T.v225906), T.w498137 →
      T.w634298 hV.w921582 →
      ∀ (j : ℕ) (hj : j < T.boundary.length), w027093.w411115 T j hj ≠ ⊤ →
        ∀ (hb : w718279 (𝟙 T.scheme) (w027093.w411115 T j hj)),
        (w027093.w410139 T j hj).v225906 →
        ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (w027093.w410139 T j hj).v623521)
          (hpr : (w519411.w673309 s).tow389887.w467916)
          (w062960 : (w389887.w705578 (w027093.w411115 T j hj) hb
              (w027093.w663906 hres hno T j hj (w027093.w006557 T j hj)
                (w027093.w969189 T j hj) s hpr)).w817765
                T.w011900 T.ideal T.mult T.boundary),
        ∀ t ≤ s.length,
          w208929 ((w027093.w119922 hres hno T j hj hb s hpr w062960).w468724 (t + 1))
            (AlgebraicGeometry.Scheme.Hom.ker
              (w027093.w217601 hres hno T j hj (w027093.w006557 T j hj)
                (w027093.w969189 T j hj) s hpr t))
  w758714 :
    ∀ (T : w933046.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
      (hj : j < T.boundary.length) (s : (w027093.w838976 T j hj).v623521)
      (hpr : (w519411.w673309 s).tow389887.w467916)
      (w062960 : (w027093.w663906 hres hno T j hj (w027093.w411859 T)
          (w027093.w207566 T) s hpr).w817765
            T.w011900 T.ideal T.mult T.boundary),
      ∀ t : ℕ,
        s.w468724 t =
          w027093.w217601 hres hno T j hj (w027093.w411859 T)
              (w027093.w207566 T) s hpr t ≫
            (w027093.w448227 hres hno T j hj s hpr w062960).w468724 t
  w148161 :
    ∀ (T : w933046.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
      (hj : j < T.boundary.length) (hb : w718279 (𝟙 T.scheme) (w027093.w411115 T j hj))
      (s : (w027093.w410139 T j hj).v623521)
      (hpr : (w519411.w673309 s).tow389887.w467916)
      (w062960 : (w389887.w705578 (w027093.w411115 T j hj) hb
          (w027093.w663906 hres hno T j hj (w027093.w006557 T j hj)
            (w027093.w969189 T j hj) s hpr)).w817765
            T.w011900 T.ideal T.mult T.boundary),
      ∀ t : ℕ,
        s.w468724 t =
          w027093.w217601 hres hno T j hj (w027093.w006557 T j hj)
              (w027093.w969189 T j hj) s hpr t ≫
            (w027093.w119922 hres hno T j hj hb s hpr w062960).w468724 (t + 1)
  w976579 :
    ∀ (X Y : Scheme.{u}) (f : X ⟶ Y) [AlgebraicGeometry.IsClosedImmersion f]
      (I : X.IdealSheafData),
      ((w896909 f I).support : Set ↥Y) ⊆
        ((AlgebraicGeometry.Scheme.Hom.ker f).support : Set ↥Y)
  w771009 :
    ∀ (T : w933046.{u}), T.v225906 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      ((w027093.w411115 T j hj).support : Set ↥T.scheme) ⊆
        ((T.boundary.get ⟨j, hj⟩).support : Set ↥T.scheme)

private def w821928 (T : w933046.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (S : T.v623521) : Prop :=
  ∃ (D : (t : ℕ) → (S.v482225 t).IdealSheafData) (b : Bool),
    (∀ t ≤ S.length, w208929 (S.w468724 t) (D t)) ∧
    D 0 = (T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom ∧
    (∀ t < S.length,
        ((S.center t).support : Set ↥(S.v482225 t)) ⊆ ((D t).support : Set ↥(S.v482225 t))) ∧
    (b = true →
      0 < S.length ∧
      IsOpen (⇑(D 0).subschemeι ⁻¹' (((S.center 0).support : Set ↥(S.v482225 0)))) ∧
      D 1 = (D 0).comap (S.w058096 0)) ∧
    (∀ t < S.length, (b = true → t ≠ 0) →
        D (t + 1) = w138317 (S.w058096 t) (S.center t) (D t)) ∧
    (w185976 S.w160347 T.mult ∩ ((D S.length).support : Set ↥(S.v482225 S.length)) = ∅) ∧
    (∀ t < S.length, (b = true → t ≠ 0) →
      ∃ J : (D t).subscheme.IdealSheafData,
        w378854 J ∧
        (∀ x : ↥(D t).subscheme,
            (D t).subschemeι x ∉ S.w354560 j t →
              ∃ V : (D t).subscheme.Opens, x ∈ V ∧
                J.comap V.ι = ((S.ideal t).comap (D t).subschemeι).comap V.ι) ∧
        w515323 (D t).subscheme ((D t).subschemeι ≫ S.w468724 t) J T.mult
          (⇑(D t).subschemeι ⁻¹' S.w354560 j t)
          ((S.center t).comap (D t).subschemeι))

private theorem w146249 {T : w933046.{u}} (j : ℕ) (hj : j < T.boundary.length)
    (S : T.v623521) (len : ℕ) (D : (t : ℕ) → (S.v482225 t).IdealSheafData) (hlen : S.length = len)
    (h1 : ∀ t ≤ len, w208929 (S.w468724 t) (D t))
    (h2 : D 0 = (T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom)
    (h3 : ∀ t < len, ((S.center t).support : Set ↥(S.v482225 t)) ⊆ ((D t).support : Set ↥(S.v482225 t)))
    (h5 : ∀ t < len, D (t + 1) = w138317 (S.w058096 t) (S.center t) (D t))
    (w911673 : w185976 (S.ideal len) T.mult ∩ ((D len).support : Set ↥(S.v482225 len)) = ∅)
    (h7 : ∀ t < len, ∃ J : (D t).subscheme.IdealSheafData,
        w378854 J ∧
        (∀ x : ↥(D t).subscheme,
            (D t).subschemeι x ∉ S.w354560 j t →
              ∃ V : (D t).subscheme.Opens, x ∈ V ∧
                J.comap V.ι = ((S.ideal t).comap (D t).subschemeι).comap V.ι) ∧
        w515323 (D t).subscheme ((D t).subschemeι ≫ S.w468724 t) J T.mult
          (⇑(D t).subschemeι ⁻¹' S.w354560 j t)
          ((S.center t).comap (D t).subschemeι)) :
    w821928 T j hj S := by
  subst hlen
  refine ⟨D, false, h1, h2, h3, fun w917417 => Bool.noConfusion w917417, fun t ht _ => h5 t ht, ?_,
    fun t ht _ => h7 t ht⟩
  rw [w570236.w433139]
  exact w911673

private theorem w495543 {T : w933046.{u}} (j : ℕ) (hj : j < T.boundary.length)
    (S : T.v623521) (len : ℕ) (hlen : S.length = len + 1)
    (w109557 : (S.v482225 0).IdealSheafData) (w387423 : (t : ℕ) → (S.v482225 (t + 1)).IdealSheafData)
    (w984677 : w208929 (S.w468724 0) w109557)
    (h1b : ∀ t ≤ len, w208929 (S.w468724 (t + 1)) (w387423 t))
    (h2 : w109557 = (T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom)
    (h3a : ((S.center 0).support : Set ↥(S.v482225 0)) ⊆ (w109557.support : Set ↥(S.v482225 0)))
    (w233372 : ∀ t < len, ((S.center (t + 1)).support : Set ↥(S.v482225 (t + 1))) ⊆
        ((w387423 t).support : Set ↥(S.v482225 (t + 1))))
    (h4 : IsOpen (⇑w109557.subschemeι ⁻¹' ((S.center 0).support : Set ↥(S.v482225 0))))
    (w110434 : w387423 0 = w109557.comap (S.w058096 0))
    (h5 : ∀ t < len, w387423 (t + 1) =
        w138317 (S.w058096 (t + 1)) (S.center (t + 1)) (w387423 t))
    (w911673 : w185976 (S.ideal (len + 1)) T.mult ∩
             ((w387423 len).support : Set ↥(S.v482225 (len + 1))) = ∅)
    (h7 : ∀ t < len, ∃ J : (w387423 t).subscheme.IdealSheafData,
        w378854 J ∧
        (∀ x : ↥(w387423 t).subscheme,
            (w387423 t).subschemeι x ∉ S.w354560 j (t + 1) →
              ∃ V : (w387423 t).subscheme.Opens, x ∈ V ∧
                J.comap V.ι = ((S.ideal (t + 1)).comap (w387423 t).subschemeι).comap V.ι) ∧
        w515323 (w387423 t).subscheme ((w387423 t).subschemeι ≫ S.w468724 (t + 1)) J T.mult
          (⇑(w387423 t).subschemeι ⁻¹' S.w354560 j (t + 1))
          ((S.center (t + 1)).comap (w387423 t).subschemeι)) :
    w821928 T j hj S := by
  refine ⟨fun t => Nat.rec (motive := fun t => (S.v482225 t).IdealSheafData) w109557
      (fun t' _ => w387423 t') t, true, ?_, h2, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | t) ht
    · exact w984677
    · rw [hlen] at ht
      exact h1b t (by omega)
  · rintro (_ | t) ht
    · exact h3a
    · rw [hlen] at ht
      exact w233372 t (by omega)
  · intro _
    refine ⟨?_, h4, w110434⟩
    rw [hlen]
    exact Nat.succ_pos len
  · rintro (_ | t) ht hbz
    · exact absurd rfl (hbz rfl)
    · rw [hlen] at ht
      exact h5 t (by omega)
  · rw [w570236.w433139, hlen]
    exact w911673
  · rintro (_ | t) ht hbz
    · exact absurd rfl (hbz rfl)
    · rw [hlen] at ht
      exact h7 t (by omega)

private theorem w351367 {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsClosedImmersion f] (I : X.IdealSheafData) :
    (w896909 f I).comap f = I :=
  w711317 f I

private theorem w760216 {X Y : Scheme.{u}} (e : X ≅ Y)
    (I : Y.IdealSheafData) (m : ℕ) (h : w185976 I m = (∅ : Set ↥Y)) :
    w185976 (I.comap e.hom) m = (∅ : Set ↥X) := by
  rw [w067517, h, Set.preimage_empty]

private theorem w852466 {k : Type u} [Field k]
    {X Y : Scheme.{u}}
    (f : X ⟶ Y) [AlgebraicGeometry.IsClosedImmersion f]
    (w043532 : X ⟶ Spec (CommRingCat.of k)) (w864074 : Y ⟶ Spec (CommRingCat.of k))
    (I Z : X.IdealSheafData) (m : ℕ) (Mem : Set ↥X) (w229520 : Set ↥Y)
    (w289734 ZY : Y.IdealSheafData)
    (hp : w043532 = f ≫ w864074)
    (w326255 : Mem ⊆ ⇑f ⁻¹' w229520)
    (hIY : w289734.comap f = I)
    (w655231 : ZY = w896909 f Z)
    (hnz : w378854 I)
    (w632393 : w515323 X w043532 I m Mem Z) :
    ∃ J : (AlgebraicGeometry.Scheme.Hom.ker f).subscheme.IdealSheafData,
      w378854 J ∧
      (∀ x : ↥(AlgebraicGeometry.Scheme.Hom.ker f).subscheme,
          (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι x ∉ w229520 →
            ∃ V : (AlgebraicGeometry.Scheme.Hom.ker f).subscheme.Opens, x ∈ V ∧
              J.comap V.ι =
                (w289734.comap (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι).comap V.ι) ∧
      w515323 (AlgebraicGeometry.Scheme.Hom.ker f).subscheme
        ((AlgebraicGeometry.Scheme.Hom.ker f).subschemeι ≫ w864074) J m
        (⇑(AlgebraicGeometry.Scheme.Hom.ker f).subschemeι ⁻¹' w229520)
        (ZY.comap (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι) := by
  have hpe : (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι ≫ w864074 =
      (w270152 f).hom ≫ w043532 := by
    rw [hp, ← Category.assoc, w889211]
  have w759487 : I.comap (w270152 f).hom =
      w289734.comap (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι := by
    rw [← hIY, ← w889211 f, Scheme.IdealSheafData.comap_comp]
  refine ⟨I.comap (w270152 f).hom,
    w393985 (w270152 f) I hnz, ?_, ?_⟩
  · intro x _
    refine ⟨⊤, trivial, ?_⟩
    exact congrArg
      (fun J => J.comap (⊤ : (AlgebraicGeometry.Scheme.Hom.ker f).subscheme.Opens).ι) w759487
  · have w497683 := w515323.w338572 (w270152 f) hpe w632393
    have hsub : ⇑(w270152 f).hom ⁻¹' Mem ⊆
        ⇑(AlgebraicGeometry.Scheme.Hom.ker f).subschemeι ⁻¹' w229520 := by
      intro x hx
      rw [Set.mem_preimage] at hx
      have h2 := w326255 hx
      rw [Set.mem_preimage] at h2
      have w055743 : ⇑(AlgebraicGeometry.Scheme.Hom.ker f).subschemeι x
          = ⇑f (⇑(w270152 f).hom x) := by
        rw [← w889211 f]
        simp
      rw [Set.mem_preimage, w055743]
      exact h2
    have w886162 : ZY.comap (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι
        = Z.comap (w270152 f).hom := by
      rw [w655231, ← w889211 f, Scheme.IdealSheafData.comap_comp,
        w351367 f Z]
    rw [w886162]
    exact w483552 hsub w497683

private theorem w002204 {T : w933046.{u}} (j : ℕ)
    (hj : j < T.boundary.length) (S : T.v623521) (hlen : S.length = 0)
    (w387345 : w208929 (S.w468724 0) ((T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom))
    (hcs : w185976 T.ideal T.mult = (∅ : Set ↥T.scheme)) :
    w821928 T j hj S := by
  refine w146249 j hj S 0
    (fun t => Nat.rec (motive := fun t => (S.v482225 t).IdealSheafData)
      ((T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom) (fun _ _ => ⊤) t) hlen ?_ rfl ?_ ?_ ?_ ?_
  · intro t ht
    obtain rfl : t = 0 := Nat.le_zero.mp ht
    exact w387345
  · intro t ht
    exact absurd ht (Nat.not_lt_zero t)
  · intro t ht
    exact absurd ht (Nat.not_lt_zero t)
  · have hz : w185976 (S.ideal 0) T.mult = (∅ : Set ↥(S.v482225 0)) := by
      rw [w570236.w263128]
      exact w760216 S.isoZero T.ideal T.mult hcs
    rw [hz, Set.empty_inter]
  · intro t ht
    exact absurd ht (Nat.not_lt_zero t)

private theorem w752634 (hres : w818840.{u})
    (T : w933046.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length) (I₀ : T.scheme.IdealSheafData)
    (E₀ : List T.scheme.IdealSheafData)
    (s : (w027093.w053637 T j hj I₀ E₀).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (t : ℕ) (ht : t < s.length) :
    AlgebraicGeometry.Scheme.Hom.ker
        (w027093.w217601 hres w901071 T j hj I₀ E₀ s hpr
          (t + 1)) =
      w138317
        ((w027093.w663906 hres w901071 T j hj I₀ E₀ s hpr).map t)
        ((w027093.w663906 hres w901071 T j hj I₀ E₀ s hpr).center t)
        (AlgebraicGeometry.Scheme.Hom.ker
          (w027093.w217601 hres w901071 T j hj I₀ E₀ s hpr
            t)) := by
  have hlt : t < (w519411.w673309 s).tow389887.length := by
    rw [show (w519411.w673309 s).tow389887.length = s.length from
      w519411.w661809 s]
    exact ht
  exact w149782 (T.boundary.get ⟨j, hj⟩).subschemeι
    (w519411.w673309 s).tow389887 hres w901071 hpr t hlt

private def w461681 (hres : w818840.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (w027093.w838976 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w027093.w663906 hres w901071 T j hj
        (w027093.w411859 T) (w027093.w207566 T) s hpr).w817765
          T.w011900 T.ideal T.mult T.boundary) (t : ℕ) :
    ((w027093.w448227 hres w901071 T j hj s hpr w062960).v482225
      t).IdealSheafData :=
  AlgebraicGeometry.Scheme.Hom.ker
    (w027093.w217601 hres w901071 T j hj
      (w027093.w411859 T) (w027093.w207566 T) s hpr t)

private theorem w249475 (hres : w818840.{u})
    (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (w027093.w838976 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w027093.w663906 hres w901071 T j hj
        (w027093.w411859 T) (w027093.w207566 T) s hpr).w817765
          T.w011900 T.ideal T.mult T.boundary) :
    (w027093.w448227 hres w901071 T j hj s hpr w062960).length =
      s.length :=
  w027093.w380489 hres w901071 T j hj
    (w027093.w411859 T) (w027093.w207566 T) s hpr

private theorem w954498 (hres : w818840.{u})
    (w353262 : w404000 hres w901071)
    (T : w933046.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.v225906)
    (hO : T.w498137) (hD : T.w634298 hV.w921582)
    (j : ℕ) (hj : j < T.boundary.length)
    (htop : w027093.w411115 T j hj = ⊤)
    (w013595 : (w027093.w838976 T j hj).v225906)
    (s : (w027093.w838976 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w027093.w663906 hres w901071 T j hj
        (w027093.w411859 T) (w027093.w207566 T) s hpr).w817765
          T.w011900 T.ideal T.mult T.boundary) :
    ∀ t ≤ s.length,
      w208929
        ((w027093.w448227 hres w901071 T j hj s hpr w062960).w468724 t)
        (w461681 hres T j hj s hpr w062960 t) :=
  w353262.w347286 T hV hO hD j hj htop w013595 s hpr w062960

private theorem w251511 (hres : w818840.{u})
    (w353262 : w404000 hres w901071)
    (T : w933046.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (s : (w027093.w838976 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w027093.w663906 hres w901071 T j hj
        (w027093.w411859 T) (w027093.w207566 T) s hpr).w817765
          T.w011900 T.ideal T.mult T.boundary) :
    w461681 hres T j hj s hpr w062960 0 =
      (T.boundary.get ⟨j, hj⟩).comap
        (w027093.w448227 hres w901071 T j hj s hpr
          w062960).isoZero.hom :=
  w353262.w863062 T j hj s hpr w062960

private theorem w577705 (hres : w818840.{u})
    (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (w027093.w838976 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w027093.w663906 hres w901071 T j hj
        (w027093.w411859 T) (w027093.w207566 T) s hpr).w817765
          T.w011900 T.ideal T.mult T.boundary) (t : ℕ) :
    (w027093.w448227 hres w901071 T j hj s hpr w062960).center t =
      w896909 (w027093.w217601 hres w901071 T j hj
        (w027093.w411859 T) (w027093.w207566 T) s hpr t)
        (s.center t) :=
  w027093.w800443 hres w901071
    T j hj (w027093.w411859 T) (w027093.w207566 T) s hpr t

private theorem w448334 (hres : w818840.{u})
    (w353262 : w404000 hres w901071)
    (T : w933046.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (s : (w027093.w838976 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w027093.w663906 hres w901071 T j hj
        (w027093.w411859 T) (w027093.w207566 T) s hpr).w817765
          T.w011900 T.ideal T.mult T.boundary) (t : ℕ) :
    (((w027093.w448227 hres w901071 T j hj s hpr
          w062960).center t).support :
        Set ↥((w027093.w448227 hres w901071 T j hj s hpr
          w062960).v482225 t)) ⊆
      ((w461681 hres T j hj s hpr w062960 t).support :
        Set ↥((w027093.w448227 hres w901071 T j hj s hpr
          w062960).v482225 t)) := by
  have := w027093.w125138 hres
    w901071 T j hj (w027093.w411859 T)
    (w027093.w207566 T) s hpr t
  rw [w577705 hres T j hj s hpr w062960 t]
  exact w353262.w976579 _ _
    (w027093.w217601 hres w901071 T j hj
      (w027093.w411859 T) (w027093.w207566 T) s hpr t) (s.center t)

private theorem w187833 (hres : w818840.{u})
    (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (w027093.w838976 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w027093.w663906 hres w901071 T j hj
        (w027093.w411859 T) (w027093.w207566 T) s hpr).w817765
          T.w011900 T.ideal T.mult T.boundary) :
    ∀ t < s.length,
      w461681 hres T j hj s hpr w062960 (t + 1) =
        w138317
          (((w027093.w663906 hres w901071 T j hj
                (w027093.w411859 T) (w027093.w207566 T) s
                hpr).w796055 T.w011900 T.ideal T.mult T.boundary
              w062960).w134221.w058096 t)
          (((w027093.w663906 hres w901071 T j hj
                (w027093.w411859 T) (w027093.w207566 T) s
                hpr).w796055 T.w011900 T.ideal T.mult T.boundary
              w062960).w134221.center t)
          (w461681 hres T j hj s hpr w062960 t) := by
  intro t ht
  rw [w519411.w717568, w519411.w502449]
  exact w752634 hres T j hj (w027093.w411859 T)
    (w027093.w207566 T) s hpr t ht

private theorem w124195
    (hres : w818840.{u})
    (w828552 : w676715 hres w901071)
    (T : w933046.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.v225906)
    (hO : T.w498137) (hD : T.w634298 hV.w921582)
    (j : ℕ) (hj : j < T.boundary.length)
    (htop : w027093.w411115 T j hj = ⊤)
    (w013595 : (w027093.w838976 T j hj).v225906)
    (s : (w027093.w838976 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w027093.w663906 hres w901071 T j hj
        (w027093.w411859 T) (w027093.w207566 T) s hpr).w817765
          T.w011900 T.ideal T.mult T.boundary)
    (hfin : w185976 (s.ideal s.length) T.mult = ∅) :
    w185976
        ((w027093.w448227 hres w901071 T j hj s hpr w062960).ideal
          s.length) T.mult ∩
      ((w461681 hres T j hj s hpr w062960 s.length).support :
        Set ↥((w027093.w448227 hres w901071 T j hj s hpr
          w062960).v482225 s.length)) = ∅ :=
  w828552.w794767 T hV hO hD j hj htop w013595 s hpr hfin

private theorem w643212 (hres : w818840.{u})
    (w828552 : w676715 hres w901071)
    (w353262 : w404000 hres w901071)
    (T : w933046.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.v225906)
    (hO : T.w498137) (hD : T.w634298 hV.w921582)
    (j : ℕ) (hj : j < T.boundary.length)
    (htop : w027093.w411115 T j hj = ⊤)
    (w013595 : (w027093.w838976 T j hj).v225906)
    (s : (w027093.w838976 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w027093.w663906 hres w901071 T j hj
        (w027093.w411859 T) (w027093.w207566 T) s hpr).w817765
          T.w011900 T.ideal T.mult T.boundary)
    (w632393 : ∀ t < s.length,
      w515323 (s.v482225 t) (s.w468724 t) (s.ideal t) T.mult (s.w157866 t) (s.center t)) :
    ∀ t < s.length,
      ∃ J : (w461681 hres T j hj s hpr w062960 t).subscheme.IdealSheafData,
        w378854 J ∧
        (∀ x : ↥(w461681 hres T j hj s hpr w062960 t).subscheme,
            (w461681 hres T j hj s hpr w062960 t).subschemeι x ∉
                (w027093.w448227 hres w901071 T j hj s hpr
                  w062960).w354560 j t →
              ∃ V : (w461681 hres T j hj s hpr w062960 t).subscheme.Opens, x ∈ V ∧
                J.comap V.ι =
                  (((w027093.w448227 hres w901071 T j hj s hpr
                      w062960).ideal t).comap
                    (w461681 hres T j hj s hpr w062960 t).subschemeι).comap V.ι) ∧
        w515323 (w461681 hres T j hj s hpr w062960 t).subscheme
          ((w461681 hres T j hj s hpr w062960 t).subschemeι ≫
            (w027093.w448227 hres w901071 T j hj s hpr
              w062960).w468724 t) J T.mult
          (⇑(w461681 hres T j hj s hpr w062960 t).subschemeι ⁻¹'
            (w027093.w448227 hres w901071 T j hj s hpr
              w062960).w354560 j t)
          (((w027093.w448227 hres w901071 T j hj s hpr
            w062960).center t).comap (w461681 hres T j hj s hpr w062960 t).subschemeι) := by
  intro t ht
  have := w027093.w125138 hres
    w901071 T j hj (w027093.w411859 T)
    (w027093.w207566 T) s hpr t
  exact w852466
    (w027093.w217601 hres w901071 T j hj
      (w027093.w411859 T) (w027093.w207566 T) s hpr t)
    (s.w468724 t)
    ((w027093.w448227 hres w901071 T j hj s hpr w062960).w468724 t)
    (s.ideal t) (s.center t) T.mult (s.w157866 t)
    ((w027093.w448227 hres w901071 T j hj s hpr
      w062960).w354560 j t)
    ((w027093.w448227 hres w901071 T j hj s hpr w062960).ideal t)
    ((w027093.w448227 hres w901071 T j hj s hpr w062960).center t)
    (w353262.w758714 T j hj s hpr w062960 t)
    (w353262.w528682 T j hj s hpr w062960 t ht)
    (w828552.w619565 T hV hO hD j hj htop w013595 s hpr t (le_of_lt ht))
    (w577705 hres T j hj s hpr w062960 t)
    (w570236.w156816 w653086 w013595 s t (le_of_lt ht))
    (w632393 t ht)

private theorem w349601 (hres : w818840.{u})
    (w828552 : w676715 hres w901071)
    (w353262 : w404000 hres w901071)
    (T : w933046.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.v225906)
    (hO : T.w498137) (hD : T.w634298 hV.w921582)
    (j : ℕ) (hj : j < T.boundary.length)
    (htop : w027093.w411115 T j hj = ⊤)
    (w013595 : (w027093.w838976 T j hj).v225906)
    (s : (w027093.w838976 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w027093.w663906 hres w901071 T j hj
        (w027093.w411859 T) (w027093.w207566 T) s hpr).w817765
          T.w011900 T.ideal T.mult T.boundary)
    (w632393 : ∀ t < s.length,
      w515323 (s.v482225 t) (s.w468724 t) (s.ideal t) T.mult (s.w157866 t) (s.center t))
    (hfin : w185976 (s.ideal s.length) T.mult = ∅) :
    w821928 T j hj
      (w027093.w448227 hres w901071 T j hj s hpr w062960) :=
  w146249 j hj _ s.length (w461681 hres T j hj s hpr w062960)
    (w249475 hres T j hj s hpr w062960)
    (w954498 hres w353262 T hV hO hD j hj htop w013595 s hpr w062960)
    (w251511 hres w353262 T j hj s hpr w062960)
    (fun t _ => w448334 hres w353262 T j hj s hpr w062960 t)
    (w187833 hres T j hj s hpr w062960)
    (w124195 hres w828552 T hV hO hD j hj htop w013595 s hpr w062960 hfin)
    (w643212 hres w828552 w353262 T hV hO hD j hj htop w013595 s hpr w062960 w632393)

private def w439263 (hres : w818840.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : w718279 (𝟙 T.scheme) (w027093.w411115 T j hj))
    (s : (w027093.w410139 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w389887.w705578 (w027093.w411115 T j hj) hb
        (w027093.w663906 hres w901071 T j hj
          (w027093.w006557 T j hj) (w027093.w969189 T j hj) s
          hpr)).w817765 T.w011900 T.ideal T.mult T.boundary) (t : ℕ) :
    ((w027093.w119922 hres w901071 T j hj hb s hpr w062960).v482225
      (t + 1)).IdealSheafData :=
  AlgebraicGeometry.Scheme.Hom.ker
    (w027093.w217601 hres w901071 T j hj
      (w027093.w006557 T j hj) (w027093.w969189 T j hj) s hpr t)

private theorem w990751 (hres : w818840.{u})
    (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : w718279 (𝟙 T.scheme) (w027093.w411115 T j hj))
    (s : (w027093.w410139 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w389887.w705578 (w027093.w411115 T j hj) hb
        (w027093.w663906 hres w901071 T j hj
          (w027093.w006557 T j hj) (w027093.w969189 T j hj) s
          hpr)).w817765 T.w011900 T.ideal T.mult T.boundary) :
    (w027093.w119922 hres w901071 T j hj hb s hpr w062960).length =
      s.length + 1 :=
  congrArg (fun m => m + 1)
    (w027093.w380489 hres w901071 T j hj
      (w027093.w006557 T j hj) (w027093.w969189 T j hj) s hpr)

private theorem w310241 (hres : w818840.{u})
    (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : w718279 (𝟙 T.scheme) (w027093.w411115 T j hj))
    (s : (w027093.w410139 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w389887.w705578 (w027093.w411115 T j hj) hb
        (w027093.w663906 hres w901071 T j hj
          (w027093.w006557 T j hj) (w027093.w969189 T j hj) s
          hpr)).w817765 T.w011900 T.ideal T.mult T.boundary) :
    (w027093.w119922 hres w901071 T j hj hb s hpr w062960).isoZero =
      Iso.refl T.scheme :=
  w389887.w879913 (w027093.w411115 T j hj) hb
    (w027093.w663906 hres w901071 T j hj
      (w027093.w006557 T j hj) (w027093.w969189 T j hj) s hpr)

private theorem w859523 (hres : w818840.{u})
    (T : w933046.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : w718279 (𝟙 T.scheme) (w027093.w411115 T j hj))
    (s : (w027093.w410139 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w389887.w705578 (w027093.w411115 T j hj) hb
        (w027093.w663906 hres w901071 T j hj
          (w027093.w006557 T j hj) (w027093.w969189 T j hj) s
          hpr)).w817765 T.w011900 T.ideal T.mult T.boundary) :
    (w027093.w119922 hres w901071 T j hj hb s hpr w062960).center 0 =
      w027093.w411115 T j hj :=
  w389887.w017171 (w027093.w411115 T j hj) hb
    (w027093.w663906 hres w901071 T j hj
      (w027093.w006557 T j hj) (w027093.w969189 T j hj) s hpr)

private theorem w146816 (hres : w818840.{u})
    (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : w718279 (𝟙 T.scheme) (w027093.w411115 T j hj))
    (s : (w027093.w410139 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w389887.w705578 (w027093.w411115 T j hj) hb
        (w027093.w663906 hres w901071 T j hj
          (w027093.w006557 T j hj) (w027093.w969189 T j hj) s
          hpr)).w817765 T.w011900 T.ideal T.mult T.boundary) :
    (T.boundary.get ⟨j, hj⟩).comap
        (w027093.w119922 hres w901071 T j hj hb s hpr
          w062960).isoZero.hom = T.boundary.get ⟨j, hj⟩ :=
  (congrArg (fun e => (T.boundary.get ⟨j, hj⟩).comap (Iso.hom e))
      (w310241 hres T j hj hb s hpr w062960)).trans
    (Scheme.IdealSheafData.comap_id _)

private theorem w237841 (hres : w818840.{u})
    (w353262 : w404000 hres w901071)
    (T : w933046.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.v225906)
    (j : ℕ) (hj : j < T.boundary.length)
    (hb : w718279 (𝟙 T.scheme) (w027093.w411115 T j hj))
    (s : (w027093.w410139 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w389887.w705578 (w027093.w411115 T j hj) hb
        (w027093.w663906 hres w901071 T j hj
          (w027093.w006557 T j hj) (w027093.w969189 T j hj) s
          hpr)).w817765 T.w011900 T.ideal T.mult T.boundary) :
    (((w027093.w119922 hres w901071 T j hj hb s hpr
          w062960).center 0).support :
        Set ↥((w027093.w119922 hres w901071 T j hj hb s hpr
          w062960).v482225 0)) ⊆
      ((((T.boundary.get ⟨j, hj⟩).comap
          (w027093.w119922 hres w901071 T j hj hb s hpr
            w062960).isoZero.hom).support) :
        Set ↥((w027093.w119922 hres w901071 T j hj hb s hpr
          w062960).v482225 0)) := by
  rw [w859523 hres T j hj hb s hpr w062960,
    w146816 hres T j hj hb s hpr w062960]
  exact w353262.w771009 T hV j hj

private theorem w654247
    (hres : w818840.{u})
    (w353262 : w404000 hres w901071)
    (T : w933046.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.v225906)
    (j : ℕ) (hj : j < T.boundary.length)
    (hb : w718279 (𝟙 T.scheme) (w027093.w411115 T j hj))
    (s : (w027093.w410139 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w389887.w705578 (w027093.w411115 T j hj) hb
        (w027093.w663906 hres w901071 T j hj
          (w027093.w006557 T j hj) (w027093.w969189 T j hj) s
          hpr)).w817765 T.w011900 T.ideal T.mult T.boundary) :
    IsOpen (⇑((T.boundary.get ⟨j, hj⟩).comap
        (w027093.w119922 hres w901071 T j hj hb s hpr
          w062960).isoZero.hom).subschemeι ⁻¹'
      ((((w027093.w119922 hres w901071 T j hj hb s hpr
          w062960).center 0).support) :
        Set ↥((w027093.w119922 hres w901071 T j hj hb s hpr
          w062960).v482225 0))) := by
  rw [w859523 hres T j hj hb s hpr w062960,
    w146816 hres T j hj hb s hpr w062960]
  exact w353262.w994863 T hV j hj

private theorem w915426 (hres : w818840.{u})
    (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : w718279 (𝟙 T.scheme) (w027093.w411115 T j hj))
    (s : (w027093.w410139 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w389887.w705578 (w027093.w411115 T j hj) hb
        (w027093.w663906 hres w901071 T j hj
          (w027093.w006557 T j hj) (w027093.w969189 T j hj) s
          hpr)).w817765 T.w011900 T.ideal T.mult T.boundary) (t : ℕ) :
    (w027093.w119922 hres w901071 T j hj hb s hpr
        w062960).center (t + 1) =
      w896909 (w027093.w217601 hres w901071 T j hj
        (w027093.w006557 T j hj) (w027093.w969189 T j hj) s hpr t)
        (s.center t) :=
  w027093.w800443 hres w901071
    T j hj (w027093.w006557 T j hj) (w027093.w969189 T j hj) s hpr t

private theorem w673649 (hres : w818840.{u})
    (w353262 : w404000 hres w901071)
    (T : w933046.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : w718279 (𝟙 T.scheme) (w027093.w411115 T j hj))
    (s : (w027093.w410139 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w389887.w705578 (w027093.w411115 T j hj) hb
        (w027093.w663906 hres w901071 T j hj
          (w027093.w006557 T j hj) (w027093.w969189 T j hj) s
          hpr)).w817765 T.w011900 T.ideal T.mult T.boundary) (t : ℕ) :
    (((w027093.w119922 hres w901071 T j hj hb s hpr
          w062960).center (t + 1)).support :
        Set ↥((w027093.w119922 hres w901071 T j hj hb s hpr
          w062960).v482225 (t + 1))) ⊆
      ((w439263 hres T j hj hb s hpr w062960 t).support :
        Set ↥((w027093.w119922 hres w901071 T j hj hb s hpr
          w062960).v482225 (t + 1))) := by
  have := w027093.w125138 hres
    w901071 T j hj (w027093.w006557 T j hj)
    (w027093.w969189 T j hj) s hpr t
  rw [w915426 hres T j hj hb s hpr w062960 t]
  exact w353262.w976579 _ _
    (w027093.w217601 hres w901071 T j hj
      (w027093.w006557 T j hj) (w027093.w969189 T j hj) s hpr t)
    (s.center t)

private theorem w768685 (hres : w818840.{u})
    (T : w933046.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : w718279 (𝟙 T.scheme) (w027093.w411115 T j hj))
    (s : (w027093.w410139 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916) :
    ∀ t < s.length,
      AlgebraicGeometry.Scheme.Hom.ker
          (w027093.w217601 hres w901071 T j hj
            (w027093.w006557 T j hj) (w027093.w969189 T j hj) s hpr
            (t + 1)) =
        w138317
          ((w389887.w705578 (w027093.w411115 T j hj) hb
              (w027093.w663906 hres w901071 T j hj
                (w027093.w006557 T j hj)
                (w027093.w969189 T j hj) s hpr)).map (t + 1))
          ((w389887.w705578 (w027093.w411115 T j hj) hb
              (w027093.w663906 hres w901071 T j hj
                (w027093.w006557 T j hj)
                (w027093.w969189 T j hj) s hpr)).center (t + 1))
          (AlgebraicGeometry.Scheme.Hom.ker
            (w027093.w217601 hres w901071 T j hj
              (w027093.w006557 T j hj) (w027093.w969189 T j hj) s hpr
              t)) := by
  intro t ht
  rw [w389887.w492542, w389887.w004547]
  exact w752634 hres T j hj (w027093.w006557 T j hj)
    (w027093.w969189 T j hj) s hpr t ht

private theorem w715186 (hres : w818840.{u})
    (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : w718279 (𝟙 T.scheme) (w027093.w411115 T j hj))
    (s : (w027093.w410139 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w389887.w705578 (w027093.w411115 T j hj) hb
        (w027093.w663906 hres w901071 T j hj
          (w027093.w006557 T j hj) (w027093.w969189 T j hj) s
          hpr)).w817765 T.w011900 T.ideal T.mult T.boundary) :
    ∀ t < s.length,
      w439263 hres T j hj hb s hpr w062960 (t + 1) =
        w138317
          (((w389887.w705578 (w027093.w411115 T j hj) hb
                (w027093.w663906 hres w901071 T j hj
                  (w027093.w006557 T j hj)
                  (w027093.w969189 T j hj) s hpr)).w796055
              T.w011900 T.ideal T.mult T.boundary w062960).w134221.w058096 (t + 1))
          (((w389887.w705578 (w027093.w411115 T j hj) hb
                (w027093.w663906 hres w901071 T j hj
                  (w027093.w006557 T j hj)
                  (w027093.w969189 T j hj) s hpr)).w796055
              T.w011900 T.ideal T.mult T.boundary w062960).w134221.center (t + 1))
          (w439263 hres T j hj hb s hpr w062960 t) := by
  intro t ht
  rw [w519411.w717568, w519411.w502449]
  exact w768685 hres T j hj hb s hpr t ht

private theorem w820053 (hres : w818840.{u})
    (w353262 : w404000 hres w901071)
    (T : w933046.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.v225906)
    (hO : T.w498137) (hD : T.w634298 hV.w921582)
    (j : ℕ) (hj : j < T.boundary.length)
    (w713276 : w027093.w411115 T j hj ≠ ⊤)
    (hb : w718279 (𝟙 T.scheme) (w027093.w411115 T j hj))
    (w013595 : (w027093.w410139 T j hj).v225906)
    (s : (w027093.w410139 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w389887.w705578 (w027093.w411115 T j hj) hb
        (w027093.w663906 hres w901071 T j hj
          (w027093.w006557 T j hj) (w027093.w969189 T j hj) s
          hpr)).w817765 T.w011900 T.ideal T.mult T.boundary) :
    ∀ t ≤ s.length,
      w208929
        ((w027093.w119922 hres w901071 T j hj hb s hpr
          w062960).w468724 (t + 1))
        (w439263 hres T j hj hb s hpr w062960 t) :=
  w353262.w989109 T hV hO hD j hj w713276 hb w013595 s hpr w062960

private theorem w009836 (hres : w818840.{u})
    (w353262 : w404000 hres w901071)
    (T : w933046.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : w718279 (𝟙 T.scheme) (w027093.w411115 T j hj))
    (s : (w027093.w410139 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w389887.w705578 (w027093.w411115 T j hj) hb
        (w027093.w663906 hres w901071 T j hj
          (w027093.w006557 T j hj) (w027093.w969189 T j hj) s
          hpr)).w817765 T.w011900 T.ideal T.mult T.boundary) :
    w439263 hres T j hj hb s hpr w062960 0 =
      ((T.boundary.get ⟨j, hj⟩).comap
          (w027093.w119922 hres w901071 T j hj hb s hpr
            w062960).isoZero.hom).comap
        ((w027093.w119922 hres w901071 T j hj hb s hpr
          w062960).w058096 0) :=
  w353262.w384252 T j hj hb s hpr w062960

private theorem w538913
    (hres : w818840.{u})
    (w828552 : w676715 hres w901071)
    (T : w933046.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.v225906)
    (hO : T.w498137) (hD : T.w634298 hV.w921582)
    (j : ℕ) (hj : j < T.boundary.length)
    (w713276 : w027093.w411115 T j hj ≠ ⊤)
    (hb : w718279 (𝟙 T.scheme) (w027093.w411115 T j hj))
    (w013595 : (w027093.w410139 T j hj).v225906)
    (s : (w027093.w410139 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w389887.w705578 (w027093.w411115 T j hj) hb
        (w027093.w663906 hres w901071 T j hj
          (w027093.w006557 T j hj) (w027093.w969189 T j hj) s
          hpr)).w817765 T.w011900 T.ideal T.mult T.boundary)
    (hfin : w185976 (s.ideal s.length) T.mult = ∅) :
    w185976
        ((w027093.w119922 hres w901071 T j hj hb s hpr
          w062960).ideal (s.length + 1)) T.mult ∩
      ((w439263 hres T j hj hb s hpr w062960 s.length).support :
        Set ↥((w027093.w119922 hres w901071 T j hj hb s hpr
          w062960).v482225 (s.length + 1))) = ∅ :=
  w828552.w883531 T hV hO hD j hj w713276 hb w013595 s hpr hfin

private theorem w573127 (hres : w818840.{u})
    (w828552 : w676715 hres w901071)
    (w353262 : w404000 hres w901071)
    (T : w933046.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.v225906)
    (hO : T.w498137) (hD : T.w634298 hV.w921582)
    (j : ℕ) (hj : j < T.boundary.length)
    (w713276 : w027093.w411115 T j hj ≠ ⊤)
    (hb : w718279 (𝟙 T.scheme) (w027093.w411115 T j hj))
    (w013595 : (w027093.w410139 T j hj).v225906)
    (s : (w027093.w410139 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w389887.w705578 (w027093.w411115 T j hj) hb
        (w027093.w663906 hres w901071 T j hj
          (w027093.w006557 T j hj) (w027093.w969189 T j hj) s
          hpr)).w817765 T.w011900 T.ideal T.mult T.boundary)
    (w632393 : ∀ t < s.length,
      w515323 (s.v482225 t) (s.w468724 t) (s.ideal t) T.mult (s.w157866 t) (s.center t)) :
    ∀ t < s.length,
      ∃ J : (w439263 hres T j hj hb s hpr w062960 t).subscheme.IdealSheafData,
        w378854 J ∧
        (∀ x : ↥(w439263 hres T j hj hb s hpr w062960 t).subscheme,
            (w439263 hres T j hj hb s hpr w062960 t).subschemeι x ∉
                (w027093.w119922 hres w901071 T j hj hb s hpr
                  w062960).w354560 j (t + 1) →
              ∃ V : (w439263 hres T j hj hb s hpr w062960 t).subscheme.Opens, x ∈ V ∧
                J.comap V.ι =
                  (((w027093.w119922 hres w901071 T j hj hb s hpr
                      w062960).ideal (t + 1)).comap
                    (w439263 hres T j hj hb s hpr w062960 t).subschemeι).comap V.ι) ∧
        w515323 (w439263 hres T j hj hb s hpr w062960 t).subscheme
          ((w439263 hres T j hj hb s hpr w062960 t).subschemeι ≫
            (w027093.w119922 hres w901071 T j hj hb s hpr
              w062960).w468724 (t + 1)) J T.mult
          (⇑(w439263 hres T j hj hb s hpr w062960 t).subschemeι ⁻¹'
            (w027093.w119922 hres w901071 T j hj hb s hpr
              w062960).w354560 j (t + 1))
          (((w027093.w119922 hres w901071 T j hj hb s hpr
            w062960).center (t + 1)).comap
              (w439263 hres T j hj hb s hpr w062960 t).subschemeι) := by
  intro t ht
  have := w027093.w125138 hres
    w901071 T j hj (w027093.w006557 T j hj)
    (w027093.w969189 T j hj) s hpr t
  exact w852466
    (w027093.w217601 hres w901071 T j hj
      (w027093.w006557 T j hj) (w027093.w969189 T j hj) s hpr t)
    (s.w468724 t)
    ((w027093.w119922 hres w901071 T j hj hb s hpr
      w062960).w468724 (t + 1))
    (s.ideal t) (s.center t) T.mult (s.w157866 t)
    ((w027093.w119922 hres w901071 T j hj hb s hpr
      w062960).w354560 j (t + 1))
    ((w027093.w119922 hres w901071 T j hj hb s hpr
      w062960).ideal (t + 1))
    ((w027093.w119922 hres w901071 T j hj hb s hpr
      w062960).center (t + 1))
    (w353262.w148161 T j hj hb s hpr w062960 t)
    (w353262.w555562 T j hj hb s hpr w062960 t ht)
    (w828552.w370845 T hV hO hD j hj w713276 hb w013595 s hpr t (le_of_lt ht))
    (w915426 hres T j hj hb s hpr w062960 t)
    (w570236.w156816 w653086 w013595 s t (le_of_lt ht))
    (w632393 t ht)

private theorem w745062 (hres : w818840.{u})
    (w828552 : w676715 hres w901071)
    (w353262 : w404000 hres w901071)
    (T : w933046.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.v225906)
    (hO : T.w498137) (hD : T.w634298 hV.w921582)
    (j : ℕ) (hj : j < T.boundary.length)
    (w713276 : w027093.w411115 T j hj ≠ ⊤)
    (hb : w718279 (𝟙 T.scheme) (w027093.w411115 T j hj))
    (w013595 : (w027093.w410139 T j hj).v225906)
    (s : (w027093.w410139 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w389887.w705578 (w027093.w411115 T j hj) hb
        (w027093.w663906 hres w901071 T j hj
          (w027093.w006557 T j hj) (w027093.w969189 T j hj) s
          hpr)).w817765 T.w011900 T.ideal T.mult T.boundary)
    (w632393 : ∀ t < s.length,
      w515323 (s.v482225 t) (s.w468724 t) (s.ideal t) T.mult (s.w157866 t) (s.center t))
    (hfin : w185976 (s.ideal s.length) T.mult = ∅) :
    w821928 T j hj
      (w027093.w119922 hres w901071 T j hj hb s hpr w062960) :=
  w495543 j hj _ s.length (w990751 hres T j hj hb s hpr w062960)
    ((T.boundary.get ⟨j, hj⟩).comap
      (w027093.w119922 hres w901071 T j hj hb s hpr w062960).isoZero.hom)
    (w439263 hres T j hj hb s hpr w062960)
    (w353262.w718069 T hV j hj
      (w027093.w119922 hres w901071 T j hj hb s hpr w062960))
    (w820053 hres w353262 T hV hO hD j hj w713276 hb w013595 s hpr w062960)
    rfl
    (w237841 hres w353262 T hV j hj hb s hpr w062960)
    (fun t _ => w673649 hres w353262 T j hj hb s hpr w062960 t)
    (w654247 hres w353262 T hV j hj hb s hpr w062960)
    (w009836 hres w353262 T j hj hb s hpr w062960)
    (w715186 hres T j hj hb s hpr w062960)
    (w538913 hres w828552 T hV hO hD j hj w713276 hb w013595 s hpr w062960 hfin)
    (w573127 hres w828552 w353262 T hV hO hD j hj w713276 hb w013595 s hpr w062960 w632393)

theorem w046525
    (hres : w818840.{u})
    (w828552 : w676715 hres w901071)
    (w353262 : w404000 hres w901071)
    (n : ℕ) (L O : w015599.{u})
    (hL : w715467 (fun d => d < n) L O) (j : ℕ) :
    ∀ (T : w933046.{u}) (hV : T.v225906), T.dim ≤ n → T.w498137 →
      T.w634298 hV.w921582 → ∀ hj : j < T.boundary.length,
        ∃ (D : (t : ℕ) → (((w605563 hres).w645358 L j T).v482225 t).IdealSheafData)
          (b : Bool),
          (∀ t ≤ ((w605563 hres).w645358 L j T).length,
              w208929 (((w605563 hres).w645358 L j T).w468724 t) (D t)) ∧
          D 0 = (T.boundary.get ⟨j, hj⟩).comap
              ((w605563 hres).w645358 L j T).isoZero.hom ∧
          (∀ t < ((w605563 hres).w645358 L j T).length,
              ((((w605563 hres).w645358 L j T).center t).support :
                  Set ↥(((w605563 hres).w645358 L j T).v482225 t)) ⊆
                ((D t).support : Set ↥(((w605563 hres).w645358 L j T).v482225 t))) ∧
          (b = true →
            0 < ((w605563 hres).w645358 L j T).length ∧
            IsOpen (⇑(D 0).subschemeι ⁻¹'
              (((((w605563 hres).w645358 L j T).center 0).support :
                Set ↥(((w605563 hres).w645358 L j T).v482225 0)))) ∧
            D 1 = (D 0).comap (((w605563 hres).w645358 L j T).w058096 0)) ∧
          (∀ t < ((w605563 hres).w645358 L j T).length, (b = true → t ≠ 0) →
              D (t + 1) =
                w138317 (((w605563 hres).w645358 L j T).w058096 t)
                  (((w605563 hres).w645358 L j T).center t) (D t)) ∧
          (w185976 ((w605563 hres).w645358 L j T).w160347 T.mult ∩
              ((D ((w605563 hres).w645358 L j T).length).support :
                Set ↥(((w605563 hres).w645358 L j T).v482225
                  ((w605563 hres).w645358 L j T).length)) = ∅) ∧
          (∀ t < ((w605563 hres).w645358 L j T).length, (b = true → t ≠ 0) →
            ∃ J : (D t).subscheme.IdealSheafData,
              w378854 J ∧
              (∀ x : ↥(D t).subscheme,
                  (D t).subschemeι x ∉
                      ((w605563 hres).w645358 L j T).w354560 j t →
                    ∃ V : (D t).subscheme.Opens, x ∈ V ∧
                      J.comap V.ι =
                        ((((w605563 hres).w645358 L j T).ideal t).comap
                          (D t).subschemeι).comap V.ι) ∧
              w515323 (D t).subscheme
                ((D t).subschemeι ≫ ((w605563 hres).w645358 L j T).w468724 t) J T.mult
                (⇑(D t).subschemeι ⁻¹'
                  ((w605563 hres).w645358 L j T).w354560 j t)
                ((((w605563 hres).w645358 L j T).center t).comap (D t).subschemeι)) := by
  intro T hV hdim hO hD hj
  have w793440 : AlgebraicGeometry.IsNoetherian T.scheme :=
    w027093.w298381 T hV
  show w821928 T j hj ((w605563 hres).w645358 L j T)
  rw [w131387 hres L j T]
  by_cases hcs : w185976 T.ideal T.mult = (∅ : Set ↥T.scheme)
  · rw [w027093.w506201 hres w901071 T
      (fun S _ => L S) j hj hcs]
    exact w002204 j hj
      (w035775 T.w011900 T.ideal T.mult T.boundary)
      (w201630 T.w011900 T.ideal T.mult T.boundary)
      (w353262.w718069 T hV j hj
        (w035775 T.w011900 T.ideal T.mult T.boundary)) hcs
  · have w364689 : (w185976 T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hcs
    rcases w027093.w714426 hres w828552 L j T hV hj hO hD hcs with
      ⟨htop, hpr, w724919, heq⟩ | ⟨w713276, hb, hpr, w724919, heq⟩
    · have w013595 : (w027093.w838976 T j hj).v225906 :=
        w828552.w817081 T hV hO hD j hj htop
      have w079685 : (w027093.w838976 T j hj).dim < n :=
        lt_of_lt_of_le (w828552.w206568 T hV w364689 j hj
          (w027093.w411859 T) (w027093.w207566 T)) hdim
      have hfin : w185976 ((L (w027093.w838976 T j hj)).ideal
          (L (w027093.w838976 T j hj)).length) T.mult = ∅ := by
        have hr := hL.w127779 (w027093.w838976 T j hj) w013595 w079685
        rw [w570236.w643998, w570236.w433139] at hr
        exact hr
      rw [heq w724919]
      exact w349601 hres w828552 w353262 T hV hO hD j hj htop w013595
        (L (w027093.w838976 T j hj)) hpr w724919
        (fun t ht => hL.cert (w027093.w838976 T j hj) w013595 w079685 t ht) hfin
    · have w013595 : (w027093.w410139 T j hj).v225906 :=
        w828552.w550687 T hV hO hD j hj w713276
      have w079685 : (w027093.w410139 T j hj).dim < n :=
        lt_of_lt_of_le (w828552.w206568 T hV w364689 j hj
          (w027093.w006557 T j hj) (w027093.w969189 T j hj)) hdim
      have hfin : w185976 ((L (w027093.w410139 T j hj)).ideal
          (L (w027093.w410139 T j hj)).length) T.mult = ∅ := by
        have hr := hL.w127779 (w027093.w410139 T j hj) w013595 w079685
        rw [w570236.w643998, w570236.w433139] at hr
        exact hr
      rw [heq w724919]
      exact w745062 hres w828552 w353262 T hV hO hD j hj w713276 hb w013595
        (L (w027093.w410139 T j hj)) hpr w724919
        (fun t ht => hL.cert (w027093.w410139 T j hj) w013595 w079685 t ht) hfin

end w947660

end
