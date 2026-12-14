import P.M83199

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace w439130.w705092.w151119.w438592.v100749.w488337

open w439130.w705092.w151119

variable {R : Type} [CommRing R] [IsDomain R]

theorem v567804 (hK : v983226) {δ : ℕ} {G : w042895 R} {X : Fin 3 → R⸨X⸩}
    (hP : w747219 δ G X) {n : ℕ} {H : w042895 R} (hH : H.IsHomogeneous n) (w795580 : degreeOf 2 H < δ)
    (h0 : aeval X H = 0) : H = 0 := by
  obtain ⟨Q, rfl⟩ := hK δ R G X hP n H hH h0
  by_contra w713276
  rw [degreeOf_mul_eq (left_ne_zero_of_mul w713276) (right_ne_zero_of_mul w713276)] at w795580
  have hmem : Finsupp.single 2 δ ∈ G.support := by
    rw [mem_support_iff, hP.2.2.1]
    exact one_ne_zero
  have hG : δ ≤ degreeOf 2 G := by simpa using monomial_le_degreeOf 2 hmem
  omega

end w439130.w705092.w151119.w438592.v100749.w488337
