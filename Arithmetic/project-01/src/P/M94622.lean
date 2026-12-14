import P.M43338
import P.M67629

noncomputable section
namespace w439130.D
open Polynomial NumberField

section Ring
variable {R : Type} [CommRing R]

def w759515 (A T : ℕ) (u : R[X][X]) : Prop := u.natDegree ≤ A ∧ ∀ i, (u.coeff i).natDegree ≤ T

def w632723 (u : R[X][X]) : R[X][X] := ∑ j ∈ u.support, monomial j (derivative (u.coeff j))

def w312041 (G u : R[X][X]) : R[X][X] := derivative G * w632723 u - w632723 G * derivative u

def w710569 (G : (MvPolynomial (Fin 2) R)[X]) : R[X][X] :=
  G.map (MvPolynomial.aeval ![(1 : R[X]), (Polynomial.X : R[X])]).toRingHom

def w554553 (A T : ℕ) (k : Fin ((A + 1) * (T + 1))) : ℕ × ℕ :=
  ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2)

def w799082 (e : ℕ × ℕ) : R[X][X] := monomial e.1 (monomial e.2 1)

def w112503 (P : R[X][X]) (e : ℕ × ℕ) : R := (P.coeff e.1).coeff e.2

def w885033 (G u : R[X][X]) : R[X][X] := derivative G * w312041 G u - u * w312041 G (derivative G)

def w561450 (a N : ℕ) : ℕ := (N - 1 + 1) * (a * N + 1) + (2 * N + 1) * (2 * a * N + 1)

def w843190 (a N : ℕ) : ℕ := (N - 1 + 1) * (a * N + 1) + (N - 1 + 1) * (a * N + 1)

def w343343 (a N : ℕ) (G : R[X][X]) :
    Matrix (Fin ((3 * N + 1) * (3 * a * N + 1))) (Fin (w561450 a N)) R := fun o c =>
  w112503 (Fin.addCases (motive := fun _ => R[X][X]) (fun w144888 => w885033 G (w799082 (w554553 (N - 1) (a * N) w144888)))
    (fun w364621 => -(G * w799082 (w554553 (2 * N) (2 * a * N) w364621))) c) (w554553 (3 * N) (3 * a * N) o)

def w477402 (a N : ℕ) (G : R[X][X]) :
    Matrix (Fin ((2 * N + 1) * (2 * a * N + 1))) (Fin (w843190 a N)) R := fun o c =>
  w112503 (Fin.addCases (motive := fun _ => R[X][X]) (fun w040329 => w799082 (w554553 (N - 1) (a * N) w040329) * G)
    (fun w093081 => w799082 (w554553 (N - 1) (a * N) w093081) * derivative G) c) (w554553 (2 * N) (2 * a * N) o)
end Ring

def w063382 {K : Type} [Field K] (G u w : K[X][X]) : Prop :=
  derivative G * w443779 G u - u * w443779 G (derivative G) = G * w

def w694986 : Prop :=
  ∀ (a N : ℕ) (R : Type) [CommRing R] (G : R[X][X]) (K : Type) [Field K] (φ : R →+* K), 1 ≤ N →
    w759515 N (a * N) (G.map (mapRingHom φ)) →
    ((∀ u w : K[X][X], w759515 (N - 1) (a * N) u → w759515 (2 * N) (2 * a * N) w → w063382 (G.map (mapRingHom φ)) u w →
        w = 0 ∧ ∃ c : K, u = C (C c) * derivative (G.map (mapRingHom φ))) →
      w561450 a N ≤ ((w343343 a N G).map φ).rank + 1) ∧
    (derivative (G.map (mapRingHom φ)) ≠ 0 → ∀ u w : K[X][X], w759515 (N - 1) (a * N) u → w759515 (2 * N) (2 * a * N) w →
      w063382 (G.map (mapRingHom φ)) u w → (w ≠ 0 ∨ ∀ c : K, u ≠ C (C c) * derivative (G.map (mapRingHom φ))) →
      ((w343343 a N G).map φ).rank + 2 ≤ w561450 a N) ∧
    ((∀ x y : K[X][X], w759515 (N - 1) (a * N) x → w759515 (N - 1) (a * N) y →
        x * G.map (mapRingHom φ) + y * derivative (G.map (mapRingHom φ)) = 0 → x = 0 ∧ y = 0) →
      w843190 a N ≤ ((w477402 a N G).map φ).rank) ∧
    (∀ x y : K[X][X], w759515 (N - 1) (a * N) x → w759515 (N - 1) (a * N) y →
      x * G.map (mapRingHom φ) + y * derivative (G.map (mapRingHom φ)) = 0 → (x ≠ 0 ∨ y ≠ 0) →
      ((w477402 a N G).map φ).rank < w843190 a N)

def w915029 : Prop :=
  w932530 → ∀ (L : Type) [Field L] [CharZero L] (N : ℕ) (G : L[X][X]), G.Monic → G.natDegree = N → 1 ≤ N →
    Irreducible (G.map (mapRingHom (algebraMap L (AlgebraicClosure L)))) →
    (∀ u w : L[X][X], u.natDegree ≤ N - 1 → w063382 G u w → w = 0 ∧ ∃ c : L, u = C (C c) * derivative G) ∧
    (∀ x y : L[X][X], y.natDegree < N → x * G + y * derivative G = 0 → x = 0 ∧ y = 0)

def w827997 : Prop :=
  w958597 → ∀ (K : Type) [Field K] (p : ℕ) [CharP K p] (a N : ℕ) (G G₁ G₂ : K[X][X]), G = G₁ * G₂ →
    G₁.Monic → G₂.Monic → 1 ≤ G₁.natDegree → 1 ≤ G₂.natDegree → G.natDegree = N → N < p → w654877 a (a * N : ℕ) G →
    derivative G ≠ 0 ∧
    ((∃ u w : K[X][X], w759515 (N - 1) (a * N) u ∧ w759515 (2 * N) (2 * a * N) w ∧ w063382 G u w ∧
        (w ≠ 0 ∨ ∀ c : K, u ≠ C (C c) * derivative G)) ∨
      (∃ x y : K[X][X], w759515 (N - 1) (a * N) x ∧ w759515 (N - 1) (a * N) y ∧ x * G + y * derivative G = 0 ∧
        (x ≠ 0 ∨ y ≠ 0)))

def w392837 (a N : ℕ) : ℕ := 64 * (N + 1) ^ 6 * (a * N + 1) ^ 4

def w382593 : Prop :=
  ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (w452882 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (Λ : ℝ), 0 ≤ Λ →
    w977590 a N w452882 → (∀ i m, Real.log (max 1 (house (((w452882.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    (∀ i j, Real.log (max 1 (house ((w343343 a N (w710569 w452882) i j : 𝓞 F) : F))) ≤ 2 * Λ + Real.log (w392837 a N)) ∧
    (∀ i j, Real.log (max 1 (house ((w477402 a N (w710569 w452882) i j : 𝓞 F) : F))) ≤ 2 * Λ + Real.log (w392837 a N))

end w439130.D
