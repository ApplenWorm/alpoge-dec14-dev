import Mathlib
import R.M25534
import R.M66304
import R.M03414
import R.M97060
import R.M91027
import R.M49707
import R.M87560
import R.M25029
import R.M62333
import R.M37445
import R.M64075
import R.M69943
import R.M42939
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

namespace w680114

structure w771794 : Prop where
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

theorem w738416 (h : w771794.{u}) :
    w049788.w771794.{u} where
  w402044 := w613732.w402044
  w164846 := w613732.w164846
  w563350 := _root_.w947660.w125110
  w285878 := _root_.w947660.w285878
  w481819 := h.w481819
  w192978 := h.w192978

theorem w244959 (h : w771794.{u})
    (hres : w818840.{u})
    (n : ℕ) (A B : w015599.{u})
    (hspec : w398405 (fun d => d ≤ n) A B) :
    w715467 (fun d => d ≤ n) ((w605563 hres).w984016 A) A :=
  w049788.w244959
    (w738416 h) hres n A B hspec

end w680114

end w947660

end
