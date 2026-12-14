module
public import P.M03602
public import P.M07693

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

def w364020 {n : ℕ} (lam : Fin n → ℤ) :
    MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] MvPolynomial (Fin n) ℤ :=
  aeval (Fin.lastCases (∑ l, C (lam l) * X l) X)

structure w866350 (n : ℕ) where
  w192970 : Fin n → ℤ
  others : Finset (Fin n)
  degree : ℕ
  leading : MvPolynomial (Fin (n + 1)) ℤ
  remainder : MvPolynomial (Fin (n + 1)) ℤ
  denominator : MvPolynomial (Fin (n + 1)) ℤ
  w374670 : Fin n → MvPolynomial (Fin (n + 1)) ℤ
  discriminant : MvPolynomial (Fin (n + 1)) ℤ
  w435420 : MvPolynomial (Fin (n + 1)) ℤ
  w525668 : MvPolynomial (Fin (n + 1)) ℤ

namespace w866350

variable {n : ℕ} (s : w866350 n)

def w656135 (v : Fin (n + 1)) : Prop := v ≠ Fin.last n ∧ ∀ x ∈ s.others, v ≠ x.castSucc

def w015783 (v : Fin (n + 1)) : Prop := ∀ x ∈ s.others, v ≠ x.castSucc

def w381559 : MvPolynomial (Fin (n + 1)) ℤ :=
  s.leading * X (Fin.last n) ^ s.degree + s.remainder

def w470166 (x : Fin n) : MvPolynomial (Fin (n + 1)) ℤ :=
  s.denominator * X x.castSucc - s.w374670 x

def equations : Set (MvPolynomial (Fin (n + 1)) ℤ) :=
  insert s.w381559 (s.w470166 '' s.others)

def w042895 : Prop :=
  0 < s.degree ∧ (∀ v ∈ s.leading.vars, s.w656135 v) ∧
    (∀ v ∈ s.remainder.vars, s.w015783 v) ∧ s.remainder.degreeOf (Fin.last n) < s.degree ∧
    (∀ v ∈ s.denominator.vars, s.w656135 v) ∧
    (∀ x ∈ s.others, ∀ v ∈ (s.w374670 x).vars, s.w015783 v) ∧
    (∀ v ∈ s.discriminant.vars, s.w656135 v) ∧
    s.w435420 * s.w381559 +
      s.w525668 * pderiv (Fin.last n) s.w381559 = s.discriminant

def v088177 (P : Ideal (MvPolynomial (Fin n) ℤ)) : Prop :=
  s.w042895 ∧ w364020 s.w192970 s.w381559 ∈ P ∧
    (∀ x ∈ s.others, w364020 s.w192970 (s.w470166 x) ∈ P) ∧
    w364020 s.w192970 s.leading ∉ P ∧ w364020 s.w192970 s.denominator ∉ P ∧
    w364020 s.w192970 s.discriminant ∉ P ∧
    ∀ f : MvPolynomial (Fin (n + 1)) ℤ, (∀ v ∈ f.vars, s.w015783 v) →
      f.degreeOf (Fin.last n) < s.degree → w364020 s.w192970 f ∈ P → f = 0

def w776169 (Δ : MvPolynomial (Fin (n + 1)) ℤ) (ρ w436464 : List (MvPolynomial (Fin n) ℤ)) :
    Prop :=
  s.w042895 ∧ s.leading ∣ Δ ∧ s.denominator ∣ Δ ∧ s.discriminant ∣ Δ ∧
    pderiv (Fin.last n) s.w381559 * s.denominator ^ s.others.card ∣ Δ ∧
    (∀ f ∈ ρ, Δ * rename Fin.castSucc f ∈ Ideal.span s.equations) ∧
    (∃ N : ℕ, ∀ e ∈ s.equations,
      w364020 s.w192970 Δ ^ N * w364020 s.w192970 e ^ N ∈ Ideal.ofList (ρ ++ w436464)) ∧
    w364020 s.w192970 Δ ∉ Ideal.ofList (ρ ++ w436464)

end w866350

def w444904 : Prop :=
  w868571 →
    (∀ (n : ℕ) (f : MvPolynomial (Fin n) ℤ), ∃ c : w310290, c.v324270 n = f ∧
      ∀ t ∈ c, ∃ m ∈ f.support, ∀ i : Fin n, t.1.getD i 0 = m i) ∧
    ∀ (n : ℕ) (l : List w310290) (f : MvPolynomial (Fin n) ℤ),
      f ∈ Ideal.ofList (l.map (w310290.v324270 n)) →
      ∃ cs : List w310290, cs.length = l.length ∧ (w310290.w004896 (cs.zip l)).v324270 n = f

def w779480 : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (I P : Ideal R), P ∈ I.minimalPrimes →
    ∃ σ ∉ P, ∀ f ∈ P, ∃ N : ℕ, (σ * f) ^ N ∈ I

def w020968 : Prop :=
  ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) ℤ)), (∀ c : ℤ, C c ∈ I → c = 0) →
    ∃ P ∈ I.minimalPrimes, ∀ c : ℤ, C c ∈ P → c = 0

def w463763 : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (n : ℕ) (x : Fin n → L),
    ∃ (S : Finset (Fin n)) (lam : Fin n → ℤ), AlgebraicIndependent ℤ (fun i : S => x i) ∧
      IsAlgebraic (IntermediateField.adjoin ℚ (x '' S)) (∑ i, (lam i : L) * x i) ∧
      ∀ i, x i ∈ IntermediateField.adjoin (IntermediateField.adjoin ℚ (x '' S))
        {∑ i, (lam i : L) * x i}

def w328885 : Prop :=
  ∀ (A L : Type) [CommRing A] [IsDomain A] [CharZero A] [Field L] [Algebra A L],
    Function.Injective (algebraMap A L) → ∀ w : L, IsAlgebraic A w → ∀ (k : ℕ) (z : Fin k → L),
    (∀ i, z i ∈ Subfield.closure (Set.range (algebraMap A L) ∪ {w})) →
    ∃ g : Polynomial A, 0 < g.natDegree ∧ Polynomial.aeval w g = 0 ∧
      (∀ r : Polynomial A, Polynomial.aeval w r = 0 → r.natDegree < g.natDegree → r = 0) ∧
      ∃ (δ : A) (h : Fin k → Polynomial A), δ ≠ 0 ∧
        (∀ i, algebraMap A L δ * z i = Polynomial.aeval w (h i)) ∧
        ∃ (D : A) (U B : Polynomial A), D ≠ 0 ∧
          U * g + B * Polynomial.derivative g = Polynomial.C D

def w071317 : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℤ)), P.IsPrime → (∀ c : ℤ, C c ∈ P → c = 0) →
    ∃ s : w866350 n, s.v088177 P

def w056309 : Prop :=
  w463763 → w328885 → w071317

def w398469 : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℤ)) (s : w866350 n), s.v088177 P →
    ∀ f ∈ P, ∃ k : ℕ, (s.leading * s.denominator) ^ k * rename Fin.castSucc f ∈
      Ideal.span s.equations

def w724639 : Prop :=
  w962916 → w488151 → w398469

def w592203 : Prop :=
  ∀ (n : ℕ) (ρ w436464 : List (MvPolynomial (Fin n) ℤ)),
    (∀ c : ℤ, C c ∈ Ideal.ofList (ρ ++ w436464) → c = 0) →
    ∃ (s : w866350 n) (Δ : MvPolynomial (Fin (n + 1)) ℤ), s.w776169 Δ ρ w436464

def w454138 : Prop :=
  w779480 → w020968 → w071317 → w398469 →
    w592203

def w600772 : Prop :=
  ∀ (n : ℕ) (ρ w436464 : List w310290),
    (∀ c : ℤ, C c ∈ Ideal.ofList ((ρ ++ w436464).map (w310290.v324270 n)) → c = 0) →
    ∃ s : w374183, s.check n ρ w436464 = true ∧
      (s.w478615 n).v324270 n ∉ Ideal.ofList ((ρ ++ w436464).map (w310290.v324270 n))

def w686693 : Prop :=
  w868571 → w444904 → w592203 → w600772

def w053537 : Prop :=
  w868571 → w444904 → w600772 → w327527

end w439130.w611278
