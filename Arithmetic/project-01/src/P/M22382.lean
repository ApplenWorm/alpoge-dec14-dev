import P.M61294

noncomputable section
namespace w439130.w078010
open MvPolynomial w439130.V w439130.V.v817492 w439130.V.w618655 w545473

namespace w377626

theorem w939727 {s r : ℕ} {φ γ R : Type} [CommRing R] (P : w308973 s r φ) (c : γ → R)
    (x : w033810 s r φ → R) (z : v295377 s r φ R)
    (hν : ∀ l k, z.ν l k = w021680 c x (w697876 l k)) (j : ℕ) (l : Fin s ⊕ Fin r)
    (k : Fin (s + r)) :
    w021680 c x (P.v761929 (w696835 (γ := γ)) j l k) = P.v761929 z j l k := by
  unfold w308973.v761929
  split_ifs <;> simp [w696835, hν]

end w377626

theorem w164940 : w377626 := by
  intro s r φ γ R _ P c x z hν
  refine ⟨w377626.w939727 P c x z hν, fun j => ?_⟩
  rw [w982110, RingHom.map_det]
  congr 1
  ext a b
  simp [w377626.w939727 P c x z hν]

end w439130.w078010
