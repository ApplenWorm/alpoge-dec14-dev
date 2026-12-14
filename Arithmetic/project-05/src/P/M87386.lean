module
public import P.M70210

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130.w000119
open w357961 w357961.w560388.w846893 MvPolynomial NumberField w439130.v896959

namespace w489105

variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (r : ℕ)

theorem w117750 (G : MvPolynomial (Fin 2) R) :
    map f (w011551 R r G) = w011551 S r (map f G) := by
  induction G using MvPolynomial.induction_on with
  | C c => simp [w011551]
  | add P Q hP hQ => simp only [w011551, map_add] at hP hQ ⊢; rw [hP, hQ]
  | mul_X P n hP =>
    simp only [w011551, map_mul, map_X] at hP ⊢
    rw [hP]
    fin_cases n <;> simp

theorem w074075 : map f (w737894 R r) = w737894 S r := by
  simp [w737894, map_prod]

theorem w770409 : map f (w314870 R r) = w314870 S r := by
  simp [w314870, map_prod]

theorem w950979 (K' : ℕ) (G : MvPolynomial (Fin 2) R) (s₀ n₀ M : R) (j : Fin 5) :
    map f (v748800 R r K' G s₀ n₀ M j) = v748800 S r K' (map f G) (f s₀) (f n₀) (f M) j := by
  fin_cases j <;>
    simp [v748800, w117750, w074075, w770409]

end w489105

theorem w826801 : w489105 := by
  intro F _ _ p _ K _ d q r m K' σ G s₀ n₀ M L w365541 hconst
  funext x
  rw [w247660, w541013.v064536, ← MvPolynomial.eval₂_map, w489105.w950979, w365541, hconst]
  simp

end w439130.w000119
