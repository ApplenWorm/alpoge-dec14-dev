import Mathlib
import R.M25534
import R.M66304
import R.M97060
import R.M91027
import R.M49707
import R.M87560
import R.M81549
import R.M62333
import R.M81442
import R.M37445
import R.M83030
import R.M19971
import R.M42939
import R.M47901
import R.M17238
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace w947660

namespace w146254

structure w771794 : Prop where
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
              ∀ D ∈ T.boundary,
                ∀ x' : ↥X',
                  ∃ (U' : X'.Opens) (ε : ℕ),
                    x' ∈ U' ∧ (ε = 0 ∨ ε = 1) ∧
                      (ε = 1 ↔ ∃ V : T.scheme.Opens, π x' ∈ V ∧
                        (Z.support : Set ↥T.scheme) ∩ (V : Set ↥T.scheme)
                          ⊆ (D.support : Set ↥T.scheme)) ∧
                      (D.comap π).comap U'.ι =
                        (w138317 π Z D).comap U'.ι *
                          (w642662 π Z).comap U'.ι ^ ε
  w285878 :
    ∀ (T : w933046.{u}), T.v225906 →
      ∀ (J : Finset (Fin T.boundary.length)),
        ∀ C ∈ v932612 T.boundary J,
          ∀ i : Fin T.boundary.length,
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
                  ∀ w005195 : ↥X', IsGenericPoint w005195 C' →
                    w005195 ∉ (w642662 π
                        (w890471 T.boundary J₀ 𝒞 w825371)).support ∧
                      ∃ C ∈ v932612 T.boundary J,
                        C ∉ 𝒞 ∧
                          C' = closure (⇑π ⁻¹' C \
                              ((w642662 π
                                (w890471 T.boundary J₀ 𝒞 w825371)).support :
                                  Set ↥X')) ∧
                            ∀ ξ : ↥T.scheme, IsGenericPoint ξ C → π w005195 = ξ

theorem w616894 (h : w771794.{u}) : w630892.{u} where
  w406406 := w311695.w366998
  w402044 := h.w402044
  w164846 := h.w164846
  w563350 := h.w563350
  w285878 := h.w285878
  w481819 := h.w481819
  w906362 := w120771.w906362
  w696851 := fun T hT X' π Z hπ x' hx' A =>
    w450488 T hT Z X' π hπ x' hx' A
  w744815 := w120771.w744815

end w146254

namespace w049788

structure w771794 : Prop extends w146254.w771794.{u} where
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

theorem w852766 (h : w771794.{u}) : w267637.{u} where
  w192978 := h.w192978
  monomial := w146254.w616894 h.tow771794

theorem w244959 (h : w771794.{u})
    (hres : w818840.{u})
    (n : ℕ) (A B : w015599.{u})
    (hspec : w398405 (fun d => d ≤ n) A B) :
    w715467 (fun d => d ≤ n) ((w605563 hres).w984016 A) A :=
  w315634
    (w852766 h) hres n A B hspec

end w049788

end w947660
