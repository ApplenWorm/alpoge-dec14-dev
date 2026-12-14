import Mathlib
import R.M68617
import R.M86799
import R.M38065
import R.M97060
import R.M91027
import R.M37445
import R.M83030
import R.M11374
import R.M42939
import R.M20838
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

namespace w613732

theorem w354764 (T : w933046.{u}) (hT : T.v225906)
    (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme))
    (h𝒞 : 𝒞 ⊆ v932612 T.boundary J) :
    IsClosed (⋃₀ 𝒞) := by
  classical
  have hfin : 𝒞.Finite := Set.Finite.subset (w267414 T hT J) h𝒞
  rw [Set.sUnion_eq_biUnion]
  exact hfin.isClosed_biUnion
    (fun C hC => w997532 T.boundary J C (h𝒞 hC))

theorem w527843 (T : w933046.{u}) (hT : T.v225906)
    (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme))
    (h𝒞 : 𝒞 ⊆ v932612 T.boundary J)
    (w825371 : IsOpen (⇑(w265349 T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    IsClosed ((w278868 T.boundary J 𝒞 w825371 : Set ↥(w265349 T.boundary J).subscheme)) := by
  have hK : IsClosed (⋃₀ 𝒞) := w354764 T hT J 𝒞 h𝒞
  have h1 : IsOpen ((⇑(w265349 T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)ᶜ) := by
    rw [← Set.preimage_compl]
    exact ((w265349 T.boundary J).subschemeι ⁻¹ᵁ ⟨(⋃₀ 𝒞)ᶜ, hK.isOpen_compl⟩).isOpen
  exact isOpen_compl_iff.mp h1

theorem w451990 (T : w933046.{u})
    (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme))
    (w825371 : IsOpen (⇑(w265349 T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    w890471 T.boundary J 𝒞 w825371
      = w507003 (w265349 T.boundary J) (w278868 T.boundary J 𝒞 w825371) := by
  rw [w789876, w581855]

theorem w402044 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ (J : Finset (Fin T.boundary.length)),
      ∀ 𝒞 ⊆ v932612 T.boundary J,
        ∀ (w825371 : IsOpen (⇑(w265349 T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)),
          AlgebraicGeometry.Smooth
            ((w890471 T.boundary J 𝒞 w825371).subschemeι ≫ T.w011900) := by
  intro T hT J 𝒞 h𝒞 w825371
  have w387345 : AlgebraicGeometry.Smooth ((w265349 T.boundary J).subschemeι ≫ T.w011900) :=
    w120771.w906362 T hT J
  rw [w451990 T J 𝒞 w825371]
  exact w673561 (w265349 T.boundary J)
    (w278868 T.boundary J 𝒞 w825371)
    (w527843 T hT J 𝒞 h𝒞 w825371) T.w011900

theorem w164846 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ (J : Finset (Fin T.boundary.length)),
      ∀ 𝒞 ⊆ v932612 T.boundary J,
        ∀ (w825371 : IsOpen (⇑(w265349 T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)),
          w537593 T.w011900 (w890471 T.boundary J 𝒞 w825371) T.boundary := by
  classical
  intro T hT J 𝒞 h𝒞 w825371
  refine w954014 ?_
  intro x hx
  have w102252 : IsClosed
      ((w278868 T.boundary J 𝒞 w825371 : Set ↥(w265349 T.boundary J).subscheme)) :=
    w527843 T hT J 𝒞 h𝒞 w825371
  have hce : w890471 T.boundary J 𝒞 w825371
      = w507003 (w265349 T.boundary J) (w278868 T.boundary J 𝒞 w825371) :=
    w451990 T J 𝒞 w825371
  have w279517 : x ∈ ⇑(w265349 T.boundary J).subschemeι.base ''
      ((w278868 T.boundary J 𝒞 w825371 : Set ↥(w265349 T.boundary J).subscheme)) := by
    rw [← w999010 (w265349 T.boundary J)
      (w278868 T.boundary J 𝒞 w825371) w102252, ← hce]
    exact hx
  obtain ⟨U₁, w240482, hU₁⟩ := w157494 (w265349 T.boundary J)
    (w278868 T.boundary J 𝒞 w825371) x w279517
  obtain ⟨U₀, w609518, m, c₀, a, w350689, w158765, w773225⟩ :=
    (((w992416 T.w011900 T.boundary).mp hT.w240350).2 x).w196662
  have hxV : x ∈ U₀ ⊓ U₁ := ⟨w609518, w240482⟩
  have w431031 : x ∈ ((w265349 T.boundary J).support : Set ↥T.scheme) := by
    have hxs : x ∈ ⋃₀ 𝒞 := by
      rw [← w534889 T hT J 𝒞 h𝒞 w825371]
      exact hx
    obtain ⟨C, hC, hxC⟩ := hxs
    exact (h𝒞 hC).2.1 hxC
  have hbs : w360251 (w265349 T.boundary J) (U₀ ⊓ U₁)
      = ⨆ j ∈ J, w360251 (T.boundary.get j) (U₀ ⊓ U₁) :=
    w120771.w040572 (U₀ ⊓ U₁) (fun j => T.boundary.get j) J
  have h4 : w360251 (w890471 T.boundary J 𝒞 w825371) (U₀ ⊓ U₁)
      = w360251 (w265349 T.boundary J) (U₀ ⊓ U₁) := by
    rw [hce]
    exact w003548 (w265349 T.boundary J)
      (w278868 T.boundary J 𝒞 w825371) w102252 (U₀ ⊓ U₁)
      (le_trans (Scheme.Hom.preimage_mono _ inf_le_right) hU₁)
  have w468721 : ∀ j ∈ J, ∃ t : Fin m, a (j : ℕ) = some t := by
    intro j hj
    by_cases hn : a (j : ℕ) = none
    · exfalso
      have htop : w360251 (T.boundary.get j) (U₀ ⊓ U₁) = ⊤ :=
        w723250 (T.boundary.get j) inf_le_left
          (w158765 (j : ℕ) j.isLt hn)
      have hle : w360251 (T.boundary.get j) (U₀ ⊓ U₁)
          ≤ ⨆ i ∈ J, w360251 (T.boundary.get i) (U₀ ⊓ U₁) :=
        le_iSup₂ (f := fun (i : Fin T.boundary.length) (_ : i ∈ J) =>
          w360251 (T.boundary.get i) (U₀ ⊓ U₁)) j hj
      rw [htop] at hle
      have w578022 : w360251 (w265349 T.boundary J) (U₀ ⊓ U₁) = ⊤ :=
        hbs.trans (top_le_iff.mp hle)
      exact Scheme.IdealSheafData.w640278 (w265349 T.boundary J)
        w578022 hxV w431031
    · exact Option.ne_none_iff_exists'.mp hn
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin m), ∀ t : Fin m, t ∈ S ↔ ∃ j ∈ J, a (j : ℕ) = some t :=
    ⟨Finset.univ.filter (fun t => ∃ j ∈ J, a (j : ℕ) = some t), by intro t; simp⟩
  have key : ∀ j ∈ J, ∃ t : Fin m, t ∈ S ∧
      w360251 (T.boundary.get j) (U₀ ⊓ U₁)
        = (c₀.v243971 (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).w230504 {t} := by
    intro j hj
    obtain ⟨t, hat⟩ := w468721 j hj
    exact ⟨t, (hS t).mpr ⟨j, hj, hat⟩,
      w575961 inf_le_left c₀ (T.boundary.get j) {t}
        (w773225 (j : ℕ) j.isLt t hat)⟩
  have w362322 : ∀ t ∈ S, ∃ j ∈ J,
      (c₀.v243971 (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).w230504 {t}
        = w360251 (T.boundary.get j) (U₀ ⊓ U₁) := by
    intro t ht
    obtain ⟨j, hj, hat⟩ := (hS t).mp ht
    exact ⟨j, hj, (w575961 inf_le_left c₀ (T.boundary.get j) {t}
      (w773225 (j : ℕ) j.isLt t hat)).symm⟩
  refine ⟨U₀ ⊓ U₁, hxV, m, c₀.v243971 (inf_le_left : U₀ ⊓ U₁ ≤ U₀), a, S, w350689, ?_, ?_, ?_⟩
  · intro i hi w660186
    exact w723250 _ inf_le_left (w158765 i hi w660186)
  · intro i hi t w571671
    exact w575961 inf_le_left c₀ _ {t} (w773225 i hi t w571671)
  · rw [h4, hbs, w120771.w335881 T.w011900 (U₀ ⊓ U₁) m
      (c₀.v243971 (inf_le_left : U₀ ⊓ U₁ ≤ U₀)) S]
    refine le_antisymm (iSup₂_le ?_) (iSup₂_le ?_)
    · intro j hj
      obtain ⟨t, htS, heq⟩ := key j hj
      rw [heq]
      exact le_iSup₂ (f := fun (t : Fin m) (_ : t ∈ S) =>
        (c₀.v243971 (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).w230504 {t}) t htS
    · intro t ht
      obtain ⟨j, hj, heq⟩ := w362322 t ht
      rw [heq]
      exact le_iSup₂ (f := fun (j : Fin T.boundary.length) (_ : j ∈ J) =>
        w360251 (T.boundary.get j) (U₀ ⊓ U₁)) j hj

end w613732

end w947660

end
