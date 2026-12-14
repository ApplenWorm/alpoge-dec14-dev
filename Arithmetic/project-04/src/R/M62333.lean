import Mathlib
import R.M25534
import R.M73586
import R.M66304
import R.M84029
import R.M40070
import R.M97060
import R.M69892
import R.M29553
import R.M10459
import R.M91027
import R.M53566
import R.M49707
import R.M87560
import R.M37205
import R.M81549
import R.M37445
import R.M83030
import R.M11374
import R.M76036
import R.M42939
import R.M94147
import R.M85715
import R.M83336
import R.M77256
import R.M23695
import R.M17238
import R.M01475
import R.M07460
import R.M19847
import R.M99152
import R.M25883
import R.M16639
import R.M94005
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

structure w630892 : Prop where
  w406406 :
    ∀ (T : w933046.{u}), T.v225906 →
      ∀ (J : Finset (Fin T.boundary.length)),
        (v932612 T.boundary J).Nonempty → J.card < w217395 T.scheme
  w402044 :
    ∀ (T : w933046.{u}), T.v225906 →
      ∀ (J : Finset (Fin T.boundary.length)),
        ∀ 𝒞 ⊆ v932612 T.boundary J,
          ∀ (w825371 : IsOpen (⇑(w265349 T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)),
            AlgebraicGeometry.Smooth
              ((w890471 T.boundary J 𝒞 w825371).subschemeι ≫ T.w011900)
  w164846 :
    ∀ (T : w933046.{u}), T.v225906 →
      ∀ (J : Finset (Fin T.boundary.length)),
        ∀ 𝒞 ⊆ v932612 T.boundary J,
          ∀ (w825371 : IsOpen (⇑(w265349 T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)),
            w537593 T.w011900 (w890471 T.boundary J 𝒞 w825371) T.boundary
  w563350 :
    ∀ (T : w933046.{u}), T.v225906 →
      ∀ (Z : T.scheme.IdealSheafData),
        AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.w011900) →
          w537593 T.w011900 Z T.boundary →
            ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), w718279 π Z →
              ∀ D ∈ T.boundary, ∀ (x' : ↥X'),
                ∃ (U' : X'.Opens) (ε : ℕ),
                  x' ∈ U' ∧ (ε = 0 ∨ ε = 1) ∧
                    (ε = 1 ↔ ∃ V : T.scheme.Opens, π x' ∈ V ∧
                      (Z.support : Set ↥T.scheme) ∩ (V : Set ↥T.scheme) ⊆
                        (D.support : Set ↥T.scheme)) ∧
                    (D.comap π).comap U'.ι =
                      (w138317 π Z D).comap U'.ι *
                        (w642662 π Z).comap U'.ι ^ ε
  w285878 :
    ∀ (T : w933046.{u}), T.v225906 →
      ∀ (J : Finset (Fin T.boundary.length)),
        ∀ C ∈ v932612 T.boundary J,
          ∀ (i : Fin T.boundary.length),
            C ⊆ ((T.boundary.get i).support : Set ↥T.scheme) ↔ i ∈ J
  w481819 :
    ∀ (T : w933046.{u}), T.v225906 →
      ∀ (J₀ : Finset (Fin T.boundary.length)),
        ∀ 𝒞 ⊆ v932612 T.boundary J₀,
          ∀ (w825371 : IsOpen (⇑(w265349 T.boundary J₀).subschemeι ⁻¹' ⋃₀ 𝒞))
            (X' : Scheme.{u}) (π : X' ⟶ T.scheme),
            w718279 π (w890471 T.boundary J₀ 𝒞 w825371) →
              ∀ (J : Finset (Fin T.boundary.length)),
                ∀ C' ∈ v932612
                    (w442340 π (w890471 T.boundary J₀ 𝒞 w825371) T.boundary)
                    (Finset.image
                      (w141035 π (w890471 T.boundary J₀ 𝒞 w825371) T.boundary) J),
                  ∀ (w005195 : ↥X'), IsGenericPoint w005195 C' →
                    w005195 ∉ (w642662 π (w890471 T.boundary J₀ 𝒞 w825371)).support ∧
                      ∃ C ∈ v932612 T.boundary J,
                        C ∉ 𝒞 ∧
                          C' = closure (⇑π ⁻¹' C \
                              ((w642662 π
                                (w890471 T.boundary J₀ 𝒞 w825371)).support :
                                  Set ↥X')) ∧
                            ∀ (ξ : ↥T.scheme), IsGenericPoint ξ C → π w005195 = ξ
  w906362 :
    ∀ (T : w933046.{u}), T.v225906 →
      ∀ (J : Finset (Fin T.boundary.length)),
        AlgebraicGeometry.Smooth ((w265349 T.boundary J).subschemeι ≫ T.w011900)
  w696851 :
    ∀ (T : w933046.{u}), T.v225906 →
      ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (Z : T.scheme.IdealSheafData),
        w718279 π Z →
          ∀ x' ∉ (w642662 π Z).support,
            ∀ (A : T.scheme.IdealSheafData), w900427 (A.comap π) x' = w900427 A (π x')
  w744815 :
    ∀ (T : w933046.{u}), T.v225906 →
      ∀ D ∈ T.boundary, ∀ x ∈ D.support, w900427 D x = 1

theorem w063898 (hR : w630892.{u}) :
    w565862.{u} where
  w406406 := hR.w406406
  w274248 := by
    intro T hT Y k' hk q g hg hT' J 𝒞 h𝒞 w825371
    exact w947660.w274248 T hT Y k' q g hT' J 𝒞 h𝒞 w825371
  w402044 := hR.w402044
  w164846 := hR.w164846
  w321578 := by
    intro T hT J 𝒞 h𝒞 w825371
    exact w947660.w534889 T hT J 𝒞 h𝒞 w825371
  w563350 := hR.w563350
  w836994 := by
    intro T hT Y k' hk q g hg hT' J C' hC'
    exact w947660.w836994 T hT Y k' q g hT' J C' hC'
  w879052 := by
    intro T hT Y k' hk q g hg hT' J C hC y hy
    exact w947660.w879052 T hT Y k' q g hT' J C hC y hy
  w383950 := by
    intro T hT Y q h w387345 hq hV J C' hC'
    have : AlgebraicGeometry.Flat h := inferInstance
    have hV' : (T.w375917 Y T.base q h).v225906 := by
      rw [w933046.w853041]
      exact hV
    have e : w093709 T Y T.base q h = w980134 T Y q h := by
      funext j
      apply Fin.ext
      rw [w453971, w930657]
    have hC'' : C' ∈ v932612 (T.w375917 Y T.base q h).boundary
        (Finset.image (w093709 T Y T.base q h) J) := by
      rw [e]
      exact hC'
    exact w947660.w836994 T hT Y T.base q h hV' J C' hC''
  w357191 := by
    intro T hT Y q h w387345 hq hV J C hC y hy
    have : AlgebraicGeometry.Flat h := inferInstance
    have hV' : (T.w375917 Y T.base q h).v225906 := by
      rw [w933046.w853041]
      exact hV
    have e : w093709 T Y T.base q h = w980134 T Y q h := by
      funext j
      apply Fin.ext
      rw [w453971, w930657]
    obtain ⟨C', w168099, w895668, hgen⟩ :=
      w947660.w879052 T hT Y T.base q h hV' J C hC y hy
    refine ⟨C', ?_, w895668, hgen⟩
    rw [← e]
    exact w168099
  w128384 := by
    intro T hT J C hC C' hC' w713276
    exact w947660.w591296 T J (hR.w906362 T hT J) C C' hC hC' w713276
  w267414 := by
    intro T hT J
    exact w947660.w267414 T hT J
  w285878 := hR.w285878
  w481819 := hR.w481819
  w031506 := by
    intro T hT s i hi
    have h := w933046.w277306 w947660.w581410 hT s i hi
    rwa [w933046.w463065] at h
  w906362 := hR.w906362
  w857543 := by
    intro T hT s i hi
    exact w933046.v225906.v538031 w947660.w653086 hT s i hi
  w798392 := by
    intro T hT I hI
    exact w947660.w427240 T hT I hI
  w696851 := hR.w696851
  w744815 := hR.w744815
  w262428 := by
    intro T hT J 𝒞 h𝒞
    exact w947660.w347773 T hT J (hR.w906362 T hT J) 𝒞 h𝒞
  w719421 := by
    intro T hT E' hE
    apply w933046.w855075 <;> assumption

structure w849983 : Prop where
  w778748 :
    ∀ (T : w933046.{u}), T.v225906 →
      ∀ (Z : T.scheme.IdealSheafData),
        AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.w011900) →
          w537593 T.w011900 Z T.boundary →
            ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), w718279 π Z →
              ∀ (J : T.scheme.IdealSheafData) (c : ℕ),
                (∀ x ∈ Z.support, w900427 J x = (c : ℕ∞)) →
                  ∀ (J' : X'.IdealSheafData),
                    w642662 π Z ^ c * J' = J.comap π →
                      ∀ x' ∈ (w642662 π Z).support, w900427 J' x' ≤ (c : ℕ∞)
  w192978 :
    ∀ (T : w933046.{u}), T.v225906 →
      ∀ (Z : T.scheme.IdealSheafData),
        AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.w011900) →
          w537593 T.w011900 Z T.boundary →
            ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), w718279 π Z →
              ∀ D ∈ T.boundary,
                ∀ C' : Set ↥X',
                  w127129 C' ((w138317 π Z D).support : Set ↥X') →
                    ∃ (w005195 : ↥X') (C : Set ↥T.scheme),
                      C' = closure ({w005195} : Set ↥X') ∧
                        w005195 ∉ (w642662 π Z).support ∧
                          w127129 C (D.support : Set ↥T.scheme) ∧
                            ¬ C ⊆ (Z.support : Set ↥T.scheme) ∧
                              C = closure ({π w005195} : Set ↥T.scheme)
  monomial : w630892.{u}

theorem w911192 (hR : w849983.{u}) : w649854.{u} where
  w052762 := w947660.w052762
  w331507 := by
    intro T hT Z w260515 w573434 X' π hπ J c w472461 J' w592256 C' hC'
    have := hT.charZero
    have := hT.smooth
    have := hT.v980632
    have := w947660.w405925 π Z hπ
    refine w947660.w799881 T.w011900 Z T.boundary w573434 π hπ
      J c w472461 J' w592256 C' hC'.1 hC'.2.1 ?_
    intro S hirr hsub hsup
    exact hC'.2.2 S hirr hsup hsub
  w181561 := by
    intro T hT L hL w917961 f I y
    have := hT.charZero
    have := hT.smooth
    exact w947660.w753710 T.w011900 (CommRingCat.ofHom f) I y
  w778748 := hR.w778748
  w524511 := by
    intro T hT L hL w917961 f hV M N hs
    exact w947660.w566906
      (CategoryTheory.Limits.pullback.fst T.w011900 (w719513 T.base L f)) hs
  w396117 := by
    intro T hT Y q h w387345 hq hV M N hs
    exact w947660.w310435 h hs
  w580795 := by
    intro T hT
    have := hT.charZero
    have := hT.smooth
    have := hT.w921582
    have := hT.w004176
    have := hT.v980632
    exact w947660.w113941 T.w011900 T.boundary hT.w240350 T.ideal
      hT.w388907
  w290690 := by
    intro T hT M N M' N' hs hs'
    have := hT.charZero
    have := hT.smooth
    have := hT.w921582
    have := hT.w004176
    have := hT.v980632
    exact w947660.w935008 T.w011900 T.boundary hT.w240350
      hT.w388907 hs hs'
  w192978 := hR.w192978
  w657666 := w063898 hR.monomial

theorem w752868 (hR : w849983.{u})
    (hres : w818840.{u}) (n : ℕ) (A B : w015599.{u})
    (hspec : w398405 (fun d => d ≤ n) A B) :
    w715467 (fun d => d ≤ n) ((w605563 hres).w984016 A) A :=
  w111996.w244959 (w911192 hR) hres n A B hspec

end w947660

end
