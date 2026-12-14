import Mathlib
import R.M92452
import R.M25534
import R.M43716
import R.M78301
import R.M66304
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

private theorem w760789 {U V : Scheme.{u}} (j : U ⟶ V) [Mono j]
    (I : V.IdealSheafData) (lam : I.subscheme ⟶ U) (w605702 : lam ≫ j = I.subschemeι) :
    I.comap j = Scheme.Hom.ker lam := by
  have hc : I.comap j = Scheme.Hom.ker (Limits.pullback.fst j I.subschemeι) := rfl
  have hcomm : lam ≫ j = 𝟙 I.subscheme ≫ I.subschemeι := by rw [w605702, Category.id_comp]
  obtain ⟨e, w869193, w601059⟩ : ∃ e : I.subscheme ⟶ Limits.pullback j I.subschemeι,
      e ≫ Limits.pullback.fst j I.subschemeι = lam ∧
        e ≫ Limits.pullback.snd j I.subschemeι = 𝟙 I.subscheme :=
    ⟨Limits.pullback.lift lam (𝟙 I.subscheme) hcomm, Limits.pullback.lift_fst _ _ _,
      Limits.pullback.lift_snd _ _ _⟩
  have w321016 : Limits.pullback.snd j I.subschemeι ≫ lam
      = Limits.pullback.fst j I.subschemeι := by
    rw [← cancel_mono j, Category.assoc, w605702, ← Limits.pullback.condition]
  have : IsIso e := by
    refine ⟨Limits.pullback.snd j I.subschemeι, w601059, ?_⟩
    refine Limits.pullback.hom_ext ?_ ?_
    · rw [Category.assoc, w869193, w321016, Category.id_comp]
    · rw [Category.assoc, w601059, Category.comp_id, Category.id_comp]
  rw [hc]
  exact (w680901 lam (Limits.pullback.fst j I.subschemeι) e w869193).symm

theorem w348160 {U V : Scheme.{u}} (j : U ⟶ V) (K : U.IdealSheafData) :
    K.map j = Scheme.Hom.ker (K.subschemeι ≫ j) := by
  rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι]

theorem w742345 {U V : Scheme.{u}} (j : U ⟶ V) [IsClosedImmersion j]
    (L : V.IdealSheafData) (hL : Scheme.Hom.ker j ≤ L) (K : U.IdealSheafData)
    (hK : K = L.comap j) :
    Scheme.Hom.ker (K.subschemeι ≫ j) = L := by
  have hle : Scheme.Hom.ker j ≤ Scheme.Hom.ker L.subschemeι := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact hL
  have hfac : IsClosedImmersion.lift j L.subschemeι hle ≫ j = L.subschemeι := by
    rw [IsClosedImmersion.lift_fac]
  have hcomap : L.comap j = Scheme.Hom.ker (IsClosedImmersion.lift j L.subschemeι hle) :=
    w760789 j L (IsClosedImmersion.lift j L.subschemeι hle) hfac
  rw [hK, hcomap, Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
    ← Scheme.Hom.ker_comp, hfac, Scheme.IdealSheafData.ker_subschemeι]

theorem w815535 {U V : Scheme.{u}} (j : U ⟶ V) [IsClosedImmersion j]
    (L : V.IdealSheafData) (hL : Scheme.Hom.ker j ≤ L) :
    (L.comap j).map j = L := by
  rw [w348160 j (L.comap j),
    w742345 j L hL (L.comap j) rfl]

theorem w559113 {U V : Scheme.{u}} (j : U ⟶ V) [IsClosedImmersion j]
    (L : V.IdealSheafData) (hL : Scheme.Hom.ker j ≤ L) (K : U.IdealSheafData)
    (hK : K = L.comap j) : K.map j = L := by
  rw [w348160 j K, w742345 j L hL K hK]

theorem w995716 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) :
    w138317 π Z D =
      Scheme.Hom.ker
        (((D.comap π).comap (Scheme.Opens.ι (w357036 π Z))).subschemeι ≫
          Scheme.Opens.ι (w357036 π Z)) := by
  rw [w213005, w946048, w195687,
    ← w124817]
  exact w603745 (D.comap π) (w357036 π Z)

theorem w392800 {A A' A₁ w828468 : Scheme.{u}} (j : A ⟶ A') [IsClosedImmersion j]
    (Z : A.IdealSheafData) (π : A₁ ⟶ A) (π' : w828468 ⟶ A') (j₁ : A₁ ⟶ w828468)
    (hsq : j₁ ≫ π' = π ≫ j) :
    (Opens.map j₁.base).obj (w357036 π' (Scheme.Hom.ker (Z.subschemeι ≫ j))) =
      w357036 π Z := by
  have key : ((Scheme.Hom.ker (Z.subschemeι ≫ j)).comap π').comap j₁ = Z.comap π := by
    rw [← Scheme.IdealSheafData.comap_comp, hsq, Scheme.IdealSheafData.comap_comp,
      ← w348160, w711317]
  have h2 : ((Z.comap π).support : Set A₁)
      = ⇑j₁.base ⁻¹'
        ((((Scheme.Hom.ker (Z.subschemeι ≫ j)).comap π').support : Set w828468)) := by
    rw [← key, Scheme.IdealSheafData.support_comap
      ((Scheme.Hom.ker (Z.subschemeι ≫ j)).comap π') j₁]
    rfl
  apply TopologicalSpace.Opens.ext
  have h1 : (((Opens.map j₁.base).obj
        (w357036 π' (Scheme.Hom.ker (Z.subschemeι ≫ j)))) : Set A₁)
      = ⇑j₁.base ⁻¹' (((Scheme.Hom.ker (Z.subschemeι ≫ j)).comap π').support : Set w828468)ᶜ := rfl
  rw [h1, w484713, h2, Set.preimage_compl]

private theorem w341231 {A A' A₁ w828468 : Scheme.{u}} (j : A ⟶ A')
    [IsClosedImmersion j]
    (D : A.IdealSheafData) (π : A₁ ⟶ A) (π' : w828468 ⟶ A') (j₁ : A₁ ⟶ w828468) [IsClosedImmersion j₁]
    (hsq : j₁ ≫ π' = π ≫ j) (V' : w828468.Opens) [IsClosedImmersion (j₁ ∣_ V')]
    (w860412 : Scheme.Hom.ker (j₁ ∣_ V') ≤
      ((Scheme.Hom.ker (D.subschemeι ≫ j)).comap π').comap V'.ι) :
    (Scheme.Hom.ker (((D.comap π).comap (j₁ ⁻¹ᵁ V').ι).subschemeι ≫ (j₁ ⁻¹ᵁ V').ι)).map j₁
      = Scheme.Hom.ker
          ((((Scheme.Hom.ker (D.subschemeι ≫ j)).comap π').comap V'.ι).subschemeι ≫ V'.ι) := by
  have hm : (j₁ ∣_ V') ≫ V'.ι ≫ π' = (j₁ ⁻¹ᵁ V').ι ≫ π ≫ j := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, hsq]
  have w868917 :
      ((((Scheme.Hom.ker (D.subschemeι ≫ j)).comap π').comap V'.ι).comap (j₁ ∣_ V'))
        = (D.comap π).comap (j₁ ⁻¹ᵁ V').ι := by
    calc ((((Scheme.Hom.ker (D.subschemeι ≫ j)).comap π').comap V'.ι).comap (j₁ ∣_ V'))
        = (Scheme.Hom.ker (D.subschemeι ≫ j)).comap ((j₁ ∣_ V') ≫ V'.ι ≫ π') := by
          rw [Scheme.IdealSheafData.comap_comp (Scheme.Hom.ker (D.subschemeι ≫ j))
              (j₁ ∣_ V') (V'.ι ≫ π'),
            Scheme.IdealSheafData.comap_comp (Scheme.Hom.ker (D.subschemeι ≫ j)) V'.ι π']
      _ = (Scheme.Hom.ker (D.subschemeι ≫ j)).comap ((j₁ ⁻¹ᵁ V').ι ≫ π ≫ j) := by rw [hm]
      _ = (D.comap π).comap (j₁ ⁻¹ᵁ V').ι := by
          rw [Scheme.IdealSheafData.comap_comp (Scheme.Hom.ker (D.subschemeι ≫ j))
              (j₁ ⁻¹ᵁ V').ι (π ≫ j),
            Scheme.IdealSheafData.comap_comp (Scheme.Hom.ker (D.subschemeι ≫ j)) π j,
            ← w348160 j D, w711317 j D]
  have w536100 : ((((D.comap π).comap (j₁ ⁻¹ᵁ V').ι).subschemeι ≫ (j₁ ⁻¹ᵁ V').ι) ≫ j₁)
      = ((((D.comap π).comap (j₁ ⁻¹ᵁ V').ι).subschemeι ≫ (j₁ ∣_ V')) ≫ V'.ι) := by
    simp only [Category.assoc, morphismRestrict_ι]
  rw [← Scheme.Hom.ker_comp, w536100,
    Scheme.Hom.ker_comp (((D.comap π).comap (j₁ ⁻¹ᵁ V').ι).subschemeι ≫ (j₁ ∣_ V')) V'.ι,
    w742345 (j₁ ∣_ V')
      (((Scheme.Hom.ker (D.subschemeι ≫ j)).comap π').comap V'.ι) w860412
      ((D.comap π).comap (j₁ ⁻¹ᵁ V').ι) w868917.symm,
    Scheme.Hom.ker_comp
      ((((Scheme.Hom.ker (D.subschemeι ≫ j)).comap π').comap V'.ι).subschemeι) V'.ι,
    Scheme.IdealSheafData.ker_subschemeι]

theorem w507550 {A A' A₁ w828468 : Scheme.{u}} (j : A ⟶ A')
    [IsClosedImmersion j] (Z D : A.IdealSheafData) (π : A₁ ⟶ A) (π' : w828468 ⟶ A') (j₁ : A₁ ⟶ w828468)
    [IsClosedImmersion j₁] [IsNoetherian A₁] [IsNoetherian w828468]
    (hsq : j₁ ≫ π' = π ≫ j)
    (w441061 : Scheme.Hom.ker j₁ =
      w138317 π' (Scheme.Hom.ker (Z.subschemeι ≫ j)) (Scheme.Hom.ker j)) :
    Scheme.Hom.ker ((w138317 π Z D).subschemeι ≫ j₁) =
      w138317 π' (Scheme.Hom.ker (Z.subschemeι ≫ j))
        (Scheme.Hom.ker (D.subschemeι ≫ j)) := by
  have : IsClosedImmersion
      (j₁ ∣_ w357036 π' (Scheme.Hom.ker (Z.subschemeι ≫ j))) := inferInstance
  have w348618 : Scheme.Hom.ker j ≤ Scheme.Hom.ker (D.subschemeι ≫ j) := by
    rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
      ← Scheme.IdealSheafData.map_bot j]
    exact Scheme.IdealSheafData.map_mono j bot_le
  have w382373 : j₁ ⁻¹ᵁ w357036 π' (Scheme.Hom.ker (Z.subschemeι ≫ j))
      = w357036 π Z := w392800 j Z π π' j₁ hsq
  have w860412 : Scheme.Hom.ker (j₁ ∣_ w357036 π' (Scheme.Hom.ker (Z.subschemeι ≫ j)))
      ≤ ((Scheme.Hom.ker (D.subschemeι ≫ j)).comap π').comap
          (w357036 π' (Scheme.Hom.ker (Z.subschemeι ≫ j))).ι := by
    rw [← w639062 j₁
        (w357036 π' (Scheme.Hom.ker (Z.subschemeι ≫ j))), w441061,
      w771216 π' (Scheme.Hom.ker (Z.subschemeι ≫ j))
        (Scheme.Hom.ker j)]
    exact Scheme.IdealSheafData.comap_mono
      (w357036 π' (Scheme.Hom.ker (Z.subschemeι ≫ j))).ι
      (Scheme.IdealSheafData.comap_mono π' w348618)
  have w956077 : Scheme.Hom.ker ((w138317 π Z D).subschemeι ≫ j₁)
      = (w138317 π Z D).map j₁ := by
    rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι]
  rw [w956077, w995716 π Z D, ← w382373,
    w341231 j D π π' j₁ hsq
      (w357036 π' (Scheme.Hom.ker (Z.subschemeι ≫ j))) w860412]
  exact (w995716 π' (Scheme.Hom.ker (Z.subschemeι ≫ j))
    (Scheme.Hom.ker (D.subschemeι ≫ j))).symm

theorem w862782 {A A' A₁ w828468 : Scheme.{u}} (j : A ⟶ A')
    [IsClosedImmersion j] (Z D : A.IdealSheafData) (π : A₁ ⟶ A) (π' : w828468 ⟶ A') (j₁ : A₁ ⟶ w828468)
    [IsClosedImmersion j₁] [IsNoetherian A₁] [IsNoetherian w828468]
    (hsq : j₁ ≫ π' = π ≫ j)
    (w441061 : Scheme.Hom.ker j₁ = w138317 π' (Z.map j) (Scheme.Hom.ker j)) :
    (w138317 π Z D).map j₁ = w138317 π' (Z.map j) (D.map j) := by
  have w512847 : Z.map j = Scheme.Hom.ker (Z.subschemeι ≫ j) := w348160 j Z
  have hD : D.map j = Scheme.Hom.ker (D.subschemeι ≫ j) := w348160 j D
  have hT : (w138317 π Z D).map j₁
      = Scheme.Hom.ker ((w138317 π Z D).subschemeι ≫ j₁) :=
    w348160 j₁ (w138317 π Z D)
  rw [hT, hD, w512847]
  exact w507550 j Z D π π' j₁ hsq (by rw [w441061, w512847])

end w947660
