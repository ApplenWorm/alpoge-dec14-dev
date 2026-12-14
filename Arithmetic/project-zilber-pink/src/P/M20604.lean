module
public import Mathlib

@[expose] public section

open Polynomial

namespace w439130.w966260.w451509.Loc

def w665081 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (n : ℕ) (g : (WittVector p S)[X]) (a : S),
    (g.map WittVector.constantCoeff).eval a = 0 → IsUnit ((derivative (g.map WittVector.constantCoeff)).eval a) →
    ∃ Θ : WittVector p S, Θ.coeff 0 = a ∧ ∀ j < n, (g.eval Θ).coeff j = 0

def w830955 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (n : ℕ) (g : (WittVector p S)[X]) (a : S)
    (Θ w223361 : WittVector p S), IsUnit ((derivative (g.map WittVector.constantCoeff)).eval a) →
    Θ.coeff 0 = a → w223361.coeff 0 = a → (∀ j < n, (g.eval Θ).coeff j = 0) → (∀ j < n, (g.eval w223361).coeff j = 0) →
    ∀ j < n, Θ.coeff j = w223361.coeff j

def w747492 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (r n : ℕ), ∃ P : ℕ → MvPolynomial (Option (Option (Fin r × Fin n))) (ZMod p),
    (∀ j, (P j).totalDegree ≤ (2 * r + 2) ^ (j + 1) * p ^ j) ∧
    ∀ (S : Type) [CommRing S] [Algebra (ZMod p) S] (g : (WittVector p S)[X]) (a u : S) (Θ : WittVector p S),
      g.Monic → g.natDegree = r → u * (derivative (g.map WittVector.constantCoeff)).eval a = 1 → Θ.coeff 0 = a →
      (∀ j < n, (g.eval Θ).coeff j = 0) →
      ∀ j < n, Θ.coeff j = MvPolynomial.aeval (fun o : Option (Option (Fin r × Fin n)) =>
        o.elim u fun o' => o'.elim a fun li => (g.coeff li.1).coeff li.2) (P j)

end w439130.w966260.w451509.Loc
