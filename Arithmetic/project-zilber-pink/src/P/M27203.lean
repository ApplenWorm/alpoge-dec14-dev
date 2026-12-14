import P.M99866

noncomputable section
namespace w439130.w000119
open MvPolynomial

namespace w574053

variable {R : Type} [CommRing R]

lemma w171882 (j : R) : w381272 j (X 0) = X 0 - C j * X 1 := by
  simp [w381272]

lemma w340558 (j : R) : w381272 j (X 1) = X 1 := by
  simp [w381272]

lemma w680900 (j a : R) : w381272 j (C a) = C a := by
  simp [w381272, algebraMap_eq]

lemma w507403 (j : R) (p q : MvPolynomial (Fin 2) R) : w381272 j (p + q) = w381272 j p + w381272 j q := by
  simp [w381272]

lemma w914731 (j : R) (p q : MvPolynomial (Fin 2) R) : w381272 j (p * q) = w381272 j p * w381272 j q := by
  simp [w381272]

lemma w363425 (v : Fin 2 → R) (g : Fin 2 → MvPolynomial (Fin 2) R) (φ : MvPolynomial (Fin 2) R) :
    eval v (aeval g φ) = eval (fun i => eval v (g i)) φ := by
  induction φ using MvPolynomial.induction_on with
  | C a => simp [algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, eval_X]

lemma w675732 (j : R) (G : MvPolynomial (Fin 2) R) (x y : R) :
    w009707 (w381272 j G) (x + j * y) y = w009707 G x y := by
  unfold w009707 w381272
  rw [w363425]
  congr 2
  funext i
  fin_cases i <;> simp

lemma w628773 (j : R) (G : MvPolynomial (Fin 2) R) :
    w009707 (w381272 j G) 0 1 = w009707 G (-j) 1 := by
  have h := w675732 j G (-j) 1
  simpa using h

lemma w740934 (j : R) (G : MvPolynomial (Fin 2) R) (q : ℕ) (hG : G.IsHomogeneous q) :
    (w381272 j G).IsHomogeneous q := by
  have h := hG.aeval (![X 0 - C j * X 1, X 1] : Fin 2 → MvPolynomial (Fin 2) R) (n := 1) (fun i => by
    fin_cases i
    · simpa using (isHomogeneous_X R 0).sub ((isHomogeneous_C_mul_X j 1))
    · simpa using isHomogeneous_X R 1)
  rw [one_mul] at h
  unfold w381272
  exact h

lemma w990622 {S : Type} [CommRing S] (f : R →+* S) (j : R) (G : MvPolynomial (Fin 2) R) :
    map f (w381272 j G) = w381272 (f j) (map f G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [w680900]
  | add p q hp hq => simp [w507403, hp, hq]
  | mul_X p n hp =>
    rw [w914731, map_mul, hp, map_mul, w914731, map_X]
    fin_cases n <;> simp [w171882, w340558]

lemma w721008 (j : R) : w381272 (-j) (w381272 j (X 0)) = X 0 := by
  rw [w171882]
  simp [w381272, algebraMap_eq]

lemma w381866 (j : R) (G : MvPolynomial (Fin 2) R) : w381272 (-j) (w381272 j G) = G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [w680900]
  | add p q hp hq => simp [w507403, hp, hq]
  | mul_X p n hp =>
    rw [w914731, w914731, hp]
    fin_cases n
    · show p * w381272 (-j) (w381272 j (X 0)) = p * X 0
      rw [w721008]
    · simp [w340558]

end w574053

open w574053 in
theorem w687051 : w439130.w000119.w574053 := by
  intro R _ j G
  exact ⟨w740934 j G, w675732 j G, w628773 j G,
    fun S _ f => w990622 f j G, w381866 j G⟩

end w439130.w000119
