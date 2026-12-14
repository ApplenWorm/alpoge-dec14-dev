import Mathlib
import R.M25534
import R.M29553
import R.M55916
import R.M91027
import R.M56247
import R.M10244
import R.M51575
import R.M28606
import R.M19847
import R.M99152
import R.M16639
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace w947660

namespace w027093

theorem w919925 (X Y S S' : Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y) (φ : Y ⟶ X)
    (ψ : S' ⟶ S) (hpb : IsPullback σ' ψ φ σ) (hφ : AlgebraicGeometry.Smooth φ) :
    AlgebraicGeometry.Smooth ψ :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Smooth) hpb hφ

theorem w385986 (X Y : Scheme.{u}) (h : Y ⟶ X)
    [AlgebraicGeometry.Surjective h] (Z : X.IdealSheafData) (w512847 : Z ≠ ⊤) : Z.comap h ≠ ⊤ := by
  intro hc
  have hsupp : ((Z.comap h).support : Set Y) = ∅ :=
    (AlgebraicGeometry.Scheme.IdealSheafData.w241542 (Z.comap h)).1 hc
  have w713276 : ((Z.support : Set X)).Nonempty :=
    Set.nonempty_iff_ne_empty.2 fun he =>
      w512847 ((AlgebraicGeometry.Scheme.IdealSheafData.w241542 Z).2 he)
  obtain ⟨x, hx⟩ := w713276
  obtain ⟨y, rfl⟩ := AlgebraicGeometry.Surjective.surj (f := h) x
  have hy0 : y ∉ ((Z.comap h).support : Set Y) := by
    rw [hsupp]
    simp
  have hy : w947660.w787969 (Z.comap h) y = ⊤ := by
    by_contra hcon
    exact hy0 ((w947660.w784718 _ _).2 hcon)
  rw [w947660.w653483] at hy
  have w288221 : w947660.w787969 Z (h.base y) ≠ ⊤ :=
    (w947660.w784718 _ _).1 hx
  have hle := IsLocalRing.le_maximalIdeal w288221
  have hsub := (Ideal.map_mono (f := (h.stalkMap y).hom) hle).trans
    (IsLocalRing.map_maximalIdeal_le (h.stalkMap y).hom)
  rw [hy] at hsub
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_le_iff.1 hsub)

theorem w363812 (T : w933046.{u}) (hV : T.v225906) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h]
    (_hq : h ≫ T.w011900 = q) (m : ℕ) :
    w185976 (T.ideal.comap h) m = ⇑h ⁻¹' w185976 T.ideal m := by
  have : CharZero T.base := hV.charZero
  have : AlgebraicGeometry.Smooth T.w011900 := hV.smooth
  exact w947660.w193103 T.base T.w011900 h T.ideal m

private theorem w135376 (T : w933046.{u})
    (E F : List T.scheme.IdealSheafData) :
    (T.w430183 E).w430183 F = T.w430183 F := rfl

private theorem w551950 (S : w933046.{u})
    (E : List S.scheme.IdealSheafData) (w550553 : w933046.w189128 S.boundary E)
    (hV : (S.w430183 E).v225906) : S.v225906 := by
  have h1 : ((S.w430183 E).w430183 S.boundary).v225906 :=
    w933046.w855075 _ _ hV w550553.symm
  rw [w135376, w933046.w964544] at h1
  exact h1

theorem w406936 :
    ∀ (T : w933046.{u}) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base))
      (h : Y ⟶ T.scheme) (E' : List Y.IdealSheafData),
      w933046.w189128 (T.w140027 Y q h).boundary E' →
        ((T.w140027 Y q h).w430183 E').v225906 → (T.w140027 Y q h).v225906 := by
  intro T Y q h E' w550553 hV
  exact w551950 (T.w140027 Y q h) E' w550553 hV

theorem w121119
    {hres : w818840.{u}} {hno : w662383.{u}}
    (w828552 : w676715 hres hno)
    (w429827 : ∀ (T : w933046.{u}) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base))
      (h : Y ⟶ T.scheme) (E' : List Y.IdealSheafData),
      w933046.w189128 (T.w140027 Y q h).boundary E' →
        ((T.w140027 Y q h).w430183 E').v225906 → (T.w140027 Y q h).v225906) :
    ∀ (T : w933046.{u}), T.v225906 →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h], h ≫ T.w011900 = q →
        ∀ (E' : List Y.IdealSheafData),
          w933046.w189128 (T.w140027 Y q h).boundary E' →
          ∀ (j : ℕ) (hj : j < T.boundary.length) (w618255 : j < E'.length),
            List.take (j + 1) E' = List.take (j + 1) (T.w140027 Y q h).boundary →
            ((T.w140027 Y q h).w430183 E').v225906 →
              w411115 ((T.w140027 Y q h).w430183 E') j w618255 =
                (w411115 T j hj).comap h := by
  intro T hV Y q h w387345 hq E' w550553 j hj w618255 w967991 hV'
  have : AlgebraicGeometry.Smooth h := w387345
  have hj' : j < (T.w140027 Y q h).boundary.length := by
    simpa [w933046.w970315] using hj
  have w497603 : (T.w140027 Y q h).v225906 := w429827 T Y q h E' w550553 hV'
  rw [w870926 T j Y q h E' w618255 hj' w967991]
  exact w828552.w339301 T hV Y q h hq w497603 j hj hj'

theorem w670635 {hres : w818840.{u}}
    {hno : w662383.{u}} (w828552 : w676715 hres hno) :
    ∀ (T : w933046.{u}), T.v225906 →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h], h ≫ T.w011900 = q →
        ∀ (E' : List Y.IdealSheafData),
          w933046.w189128 (T.w140027 Y q h).boundary E' →
          ∀ (j : ℕ) (hj : j < T.boundary.length) (w618255 : j < E'.length),
            List.take (j + 1) E' = List.take (j + 1) (T.w140027 Y q h).boundary →
            ((T.w140027 Y q h).w430183 E').v225906 →
              w411115 ((T.w140027 Y q h).w430183 E') j w618255 =
                (w411115 T j hj).comap h :=
  w121119 w828552
    w406936

end w027093

end w947660
