module
public import P.M22951
public import P.M99431

@[expose] public section

namespace w387988

open PowerSeries

noncomputable def w685000 {R : Type} [CommRing R] (j₀ : R) (φ : R⟦X⟧) : R⟦X⟧ :=
  (2 * derivative φ * derivative (derivative (derivative φ)) - 3 * derivative (derivative φ) ^ 2) *
      ((C j₀ + X) ^ 2 * (C j₀ + X - 1728) ^ 2 * ((C j₀ + φ) ^ 2 * (C j₀ + φ - 1728) ^ 2)) +
    derivative φ ^ 4 * ((C j₀ + φ) ^ 2 - 1968 * (C j₀ + φ) + 2654208) *
      ((C j₀ + X) ^ 2 * (C j₀ + X - 1728) ^ 2) -
    derivative φ ^ 2 * ((C j₀ + X) ^ 2 - 1968 * (C j₀ + X) + 2654208) *
      ((C j₀ + φ) ^ 2 * (C j₀ + φ - 1728) ^ 2)

def w418512 (j₀ : ℤ) (N : ℕ) : ℤ :=
  2 * 1728 ^ 2 * ((N : ℤ) - 1) *
    (1728 ^ 2 * (N : ℤ) * ((N : ℤ) - 2) + if j₀ = 0 then 2654208 else 2239488)

def w779244 : Prop :=
  ∀ (R : Type) [CommRing R] (j₀ : ℤ) (φ : R⟦X⟧) (N : ℕ), j₀ = 0 ∨ j₀ = 1728 → 2 ≤ N →
    constantCoeff φ = 0 →
      coeff (N + 1) (w685000 (j₀ : R) φ) =
        (w418512 j₀ N : R) * coeff 1 φ ^ 3 * coeff N φ +
          coeff (N + 1) (w685000 (j₀ : R) (trunc N φ : R⟦X⟧))

def w761631 (Q : Polynomial ℤ) : ℕ := ∑ i ∈ Q.support, (Q.coeff i).natAbs

def w854518 (H : ℕ) (e : ℤ) (P : Polynomial ℚ) : Prop :=
  ∃ Q : Polynomial ℤ, Q.map (Int.castRingHom ℚ) = ((H : ℚ) ^ e) • P ∧
    (w761631 Q : ℚ) ≤ (H : ℚ) ^ (2 * e)

def w271538 : Prop :=
  ∀ H : ℕ, 2 ≤ H →
    (∀ (e e' : ℤ) (P : Polynomial ℚ), e ≤ e' → w854518 H e P → w854518 H e' P) ∧
    (∀ e : ℤ, w854518 H e 0) ∧
    w854518 H 0 Polynomial.X ∧
    (∀ c : ℤ, c.natAbs ≤ H → w854518 H 1 (Polynomial.C (c : ℚ))) ∧
    (∀ (e f : ℤ) (P Q : Polynomial ℚ), w854518 H e P → w854518 H f Q →
      w854518 H (e + f) (P * Q)) ∧
    (∀ (e : ℤ) (P Q : Polynomial ℚ), w854518 H e P → w854518 H e Q →
      w854518 H (e + 1) (P + Q)) ∧
    (∀ (e : ℤ) (P : Polynomial ℚ), w854518 H e P → w854518 H e (-P)) ∧
    (∀ (e : ℤ) (c : ℤ) (P : Polynomial ℚ), c.natAbs ≤ H → w854518 H e P →
      w854518 H (e + 1) (Polynomial.C (c : ℚ) * P)) ∧
    (∀ (e : ℤ) (m : ℕ) (L : ℤ) (P : Polynomial ℚ), L ≠ 0 → L ∣ (H : ℤ) ^ m →
      w854518 H e (Polynomial.C (L : ℚ) * P) → w854518 H (e + m) P) ∧
    (∀ (e : ℤ) (P : Polynomial ℚ), w854518 H e (Polynomial.X ^ 3 * P) → w854518 H e P) ∧
    (∀ (A B : (Polynomial ℚ)⟦X⟧) (w w' v : ℕ → ℤ) (M : ℕ), M + 1 ≤ H →
      (∀ i ≤ M, w854518 H (w i) (coeff i A)) → (∀ j ≤ M, w854518 H (w' j) (coeff j B)) →
      (∀ i j, i + j ≤ M → w i + w' j ≤ v (i + j)) →
        ∀ k ≤ M, w854518 H (v k + 1) (coeff k (A * B))) ∧
    (∀ (e E : ℕ) (P : Polynomial ℚ), w854518 H e P → e ≤ E →
      ∃ Q : Polynomial ℤ, Q.map (Int.castRingHom ℚ) = ((H : ℚ) ^ E) • P ∧
        ∀ i, (Q.coeff i).natAbs ≤ H ^ (E + e))

def w744607 : Prop :=
  ∀ (H N : ℕ) (j₀ : ℤ) (φ : (Polynomial ℚ)⟦X⟧), j₀ = 0 ∨ j₀ = 1728 → 2 ≤ N → 30240 ≤ H →
    N + 2 ≤ H → constantCoeff φ = 0 → coeff 1 φ = Polynomial.X →
    (∀ k, 2 ≤ k → k < N → w854518 H (100 * ((k : ℤ) - 1) - 50) (coeff k φ)) →
      w854518 H (100 * ((N : ℤ) - 1) - 60)
        (coeff (N + 1) (w685000 (j₀ : Polynomial ℚ) (trunc N φ : (Polynomial ℚ)⟦X⟧)))

def w674468 : Prop := w271538 → w744607

def w539189 : Prop :=
  w779244 → w271538 → w744607 → w721473

end w387988
