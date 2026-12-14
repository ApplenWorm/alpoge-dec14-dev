import P.M82442
import P.M14428
import P.M58321
import P.M15670

namespace w439130.w611278

theorem w548681 (hD : w631651)
    (hT : w417181) (hG : w643512) (w513829 : w343945)
    (hK : w285403) (hO : w195963)
    (w522713 : w856870) (w316529 : w256312) :
    w792947 ∧ w558099 :=
  ⟨w658061, w877767 hD hT hG w513829 hK hO w522713 w316529⟩

theorem w948744 (hD : w631651)
    (hT : w417181) (hG : w643512) (w513829 : w343945)
    (hK : w285403) (hO : w195963)
    (w522713 : w856870) (w316529 : w256312) :
    w540888 ∧ w558099 :=
  ⟨w289746, w877767 hD hT hG w513829 hK hO w522713 w316529⟩

theorem w320074 (hD : w631651)
    (hT : w417181) (hG : w643512) (w513829 : w343945)
    (hK : w285403) (hO : w195963)
    (w522713 : w856870) (w316529 : w256312)
    (hS : w525088) : w091763 ∧ w647700 ∧ w568448 :=
  ⟨w734528, w999632 hD hT hG w513829 hK hO w522713 w316529 hS,
    w909592 hD hT hG w513829 hK hO w522713 w316529 hS⟩


theorem w914367 : w792947 ∧ w558099 :=
  ⟨w658061, w753327⟩

theorem w720944 : w540888 ∧ w558099 :=
  ⟨w289746, w753327⟩

theorem w490530 :
    w091763 ∧ w647700 ∧ w568448 :=
  ⟨w734528, w909021, w260145⟩


open Module NumberField IsDedekindDomain in
theorem w533098 (g : ℕ) :
    ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K) (A : w864268 K)
      (S : Finset (HeightOneSpectrum (𝓞 K))),
      A.dim = g ∧ A.w624199 ∧ ∀ w ∉ S, A.w428201 w := by
  obtain ⟨K, hK, A, σ, Ω, S, hd, w976298, hT, hS⟩ := w595962.w895420 g
  exact ⟨K, hK, A, S, hd, ⟨σ, Ω, w976298, hT⟩, hS⟩

end w439130.w611278
