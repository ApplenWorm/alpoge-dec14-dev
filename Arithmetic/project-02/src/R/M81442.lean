import Mathlib
import R.M25534
import R.M73586
import R.M66304
import R.M84029
import R.M09965
import R.M97060
import R.M97966
import R.M78106
import R.M29553
import R.M91027
import R.M49707
import R.M87560
import R.M62333
import R.M42939
import R.M19847
import R.M99152
import R.M25883
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

theorem w177211 :
    ∀ (T : w933046.{u}), T.v225906 →
      ∀ (Z : T.scheme.IdealSheafData),
        AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.w011900) →
          w537593 T.w011900 Z T.boundary →
            ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), w718279 π Z →
              ∀ (J : T.scheme.IdealSheafData) (c : ℕ),
                (∀ x ∈ Z.support, w900427 J x = (c : ℕ∞)) →
                  ∀ (J' : X'.IdealSheafData),
                    w642662 π Z ^ c * J' = J.comap π →
                      ∀ x' ∈ (w642662 π Z).support, w900427 J' x' ≤ (c : ℕ∞) := by
  intro T hT Z w260515 w573434 X' π hπ J c w513829 J' hJ' x' hx'
  have : CharZero T.base := hT.charZero
  have : AlgebraicGeometry.Smooth T.w011900 := hT.smooth
  have hN : AlgebraicGeometry.IsNoetherian T.scheme := hT.v980632
  have w854536 : AlgebraicGeometry.IsLocallyNoetherian T.scheme := inferInstance
  have w200906 : AlgebraicGeometry.IsLocallyNoetherian X' :=
    w405925 π Z hπ
  have hsub : (Z.support : Set ↥T.scheme) ⊆ w185976 J c := by
    intro x hx
    exact (w995370 J c x).2 (w513829 x hx).ge
  have hI : J ≤ Z ^ c :=
    w545916 T.w011900 Z J T.boundary w573434 c hsub
  have w651123 : J' = w419789 π Z J c hπ hI :=
    w088102 π Z J c hπ hI J' hJ'
  rw [w651123]
  refine w400987 T.base T.w011900 π Z T.boundary
    w573434 hπ J c hI x' ?_
  have h1 : π x' ∈ (Z.support : Set ↥T.scheme) :=
    AlgebraicGeometry.Scheme.IdealSheafData.w987728.1
      (by rw [← w319826 π Z]; exact hx')
  exact le_of_eq (w513829 _ h1)

structure w267637 : Prop where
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

theorem w849983.w473068 (h : w267637.{u}) :
    w849983.{u} where
  w778748 := w177211
  w192978 := h.w192978
  monomial := h.monomial

theorem w315634
    (h : w267637.{u}) (hres : w818840.{u})
    (n : ℕ) (A B : w015599.{u})
    (hspec : w398405 (fun d => d ≤ n) A B) :
    w715467 (fun d => d ≤ n) ((w605563 hres).w984016 A) A :=
  w752868
    (w849983.w473068 h) hres n A B hspec

end w947660

end
