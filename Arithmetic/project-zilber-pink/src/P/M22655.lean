import P.M99866

noncomputable section
namespace w439130.w000119
open MvPolynomial

namespace w754252

theorem w914731 {R : Type} [CommRing R] (j : R) (a b : MvPolynomial (Fin 2) R) :
    w381272 j (a * b) = w381272 j a * w381272 j b := by
  unfold w381272
  exact map_mul _ a b

theorem w756591 {R : Type} [CommRing R] (j : R) {a b : MvPolynomial (Fin 2) R} (h : a ∣ b) :
    w381272 j a ∣ w381272 j b := by
  unfold w381272
  exact map_dvd _ h

theorem w802599 {R : Type} [CommRing R] (j : R) {a : MvPolynomial (Fin 2) R} (h : IsUnit a) :
    IsUnit (w381272 j a) := by
  unfold w381272
  exact h.map _

end w754252

open w754252 in
theorem w642953 : w754252 := by
  intro hA K _ j G hG x hx
  have hinv : w381272 j (w381272 (-j) x) = x := by
    simpa using (hA K (-j) x).2.2.2.2
  have w266882 : w381272 (-j) (w381272 j G) = G := (hA K j G).2.2.2.2
  have hd : w381272 (-j) x * w381272 (-j) x ∣ G := by
    rw [← w914731, ← w266882]
    exact w756591 (-j) hx
  rw [← hinv]
  exact w802599 j (hG _ hd)

end w439130.w000119
