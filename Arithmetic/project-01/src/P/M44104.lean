module
public import P.M24149

@[expose] public section

noncomputable section

namespace w439130.w611278

open w357961 w357961.w560388.w846893 MvPolynomial

namespace v897773

variable {ι : Type} [DecidableEq ι] (V : v897773 ι)

structure w233085 where
  w719260 : ι
  w030057 : w719260 ∈ V.dependent
  degree : ℕ
  degree_pos : 0 < degree
  leading : MvPolynomial ι ℤ
  remainder : MvPolynomial ι ℤ
  w108578 : V.eqn ⟨w719260, w030057⟩ = leading * X w719260 ^ degree + remainder
  w768566 : remainder.degreeOf w719260 < degree
  w271371 : ∀ v ∈ (V.eqn ⟨w719260, w030057⟩).vars, v ∉ V.dependent ∨ v = w719260
  w035393 : ∀ v ∈ leading.vars, v ∉ V.dependent
  denominator : MvPolynomial ι ℤ
  w131410 : ∀ v ∈ denominator.vars, v ∉ V.dependent
  w374670 : ι → MvPolynomial ι ℤ
  w674642 : ∀ x ∈ V.dependent, x ≠ w719260 → ∀ v ∈ (w374670 x).vars,
    v ∉ V.dependent ∨ v = w719260
  w534404 : ∀ x : V.dependent, (x : ι) ≠ w719260 →
    V.eqn x = denominator * X (x : ι) - w374670 x
  discriminant : MvPolynomial ι ℤ
  w066564 : ∀ v ∈ discriminant.vars, v ∉ V.dependent
  w435420 : MvPolynomial ι ℤ
  w525668 : MvPolynomial ι ℤ
  w096180 : w435420 * V.eqn ⟨w719260, w030057⟩ +
    w525668 * pderiv w719260 (V.eqn ⟨w719260, w030057⟩) = discriminant
  w555777 : leading ∣ V.Δ
  w856439 : denominator ∣ V.Δ
  w411171 : discriminant ∣ V.Δ

def v967289 : Prop := Nonempty V.w233085

end v897773

def w708422 (s : ℕ) : ℕ := (s + 2) ^ 2

def w047453 (s : ℕ) : ℕ := 8 * (s + 2) ^ 3

def w412995 (T C : ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : v897773 ι) (s : ℕ), V.v967289 →
    V.w016848 s → ∀ (K : Type) [Field K] (f : MvPolynomial ι K),
      (∀ (S : Type) [Field S] [Algebra K S] (x : ι → S), (∀ i, aeval x (V.eqn i) = 0) →
        aeval x V.Δ ≠ 0 → aeval x f = 0) →
      ∃ c : V.dependent → MvPolynomial ι K,
        (∀ i, (c i).totalDegree ≤ C s * (f.totalDegree + 1)) ∧
        map (Int.castRingHom K) V.Δ ^ (T s * (f.totalDegree + 1)) * f =
          ∑ i, c i * map (Int.castRingHom K) (V.eqn i)

def w984731 : Prop :=
  ∃ T C : ℕ → ℕ, Computable T ∧ Computable C ∧ w412995 T C

def w948098 (s : ℕ) : ℕ := 2 * (s + 1) ^ 4

def w345505 (s k : ℕ) : ℕ := k * (w948098 s + s + 1)

def w012433 (s k : ℕ) : ℕ :=
  k + (w948098 s + s + 1 + w345505 s k + k) * k + k * s

def w549131 (T : ℕ → ℕ) (s k : ℕ) : ℕ := k + T s * (w345505 s k + 1)

def w360374 (T C : ℕ → ℕ) (s k : ℕ) : ℕ :=
  k + w012433 s k + s + (w345505 s k + 1) * (s * T s + C s)

def w421118 (T k₁ p₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : v897773 ι) (s k : ℕ), V.v967289 →
    V.w016848 s → ∀ (p : ℕ) [Fact p.Prime], p₀ s k < p →
    ∀ A : v129527 (w080701.w702044 p) (fun _ : ι => 2), A ∈ w271546 p _ _ 1 k →
      (∀ (S : Type) [Field S] [Algebra (w080701.w702044 p) S] (x : w300491 p ι S), V.w884527 x →
        ev (w080701.w702044 p) _ x A = 0) →
      ∃ B : V.dependent → Fin 2 → v129527 (w080701.w702044 p) (fun _ : ι => 2),
        (∀ i j, B i j ∈ w271546 p _ _ 1 (k₁ s k)) ∧
        V.w647281 p ^ T s k * A = ∑ i, ∑ j, B i j * (V.v064536 p i).coeff j

def w698843 : Prop :=
  ∃ T k₁ p₀ : ℕ → ℕ → ℕ, Computable₂ T ∧ Computable₂ k₁ ∧ Computable₂ p₀ ∧
    w421118 T k₁ p₀

end w439130.w611278
