module
public import P.M30877
public import P.M01450

@[expose] public section

namespace w439130.w859866.w451509
open Polynomial w439130.w859866

def w494302 (r H A : ℕ) : ℕ := (3 * (r + 1) * (H + 1)) ^ (16 * r * (A + 1))

def w158403 (l₀ M : ℕ) : ℕ := 40 * (l₀ + 1) + 4 * M + 4

def w812922 (r H A : ℕ) : ℕ := w158403 (2 * H + 2) (w494302 r H A)

def w053067 : Prop :=
  ∀ (f : ℤ[X]) (H : ℕ), f ≠ 0 → (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ z : ℂ, aeval z f = 0 → ‖z‖ ≤ (H : ℝ) + 1

def w027537 : Prop :=
  ∀ (f : ℤ[X]) (H : ℕ), (f.map (Int.castRingHom ℚ)).Separable → (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ S : Finset ℤ,
    (∀ s ∈ S, ∀ t ∈ S, s ≠ t → ((2 * H + 2 : ℕ) : ℤ) < |s - t|) → ((w503104 f S).map (Int.castRingHom ℚ)).Separable

def w188751 : Prop :=
  ∀ (f : ℤ[X]) (H J : ℕ), (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ (S : Finset ℤ) (W : ℕ), S.card ≤ J → (∀ s ∈ S, |s| ≤ W) →
    ∀ i, Real.log (max 1 |((w503104 f S).coeff i : ℝ)|) ≤
      J * Real.log (((f.natDegree + 1) * (H + 1) : ℕ) : ℝ) + J * f.natDegree * Real.log (1 + W)

def w300337 : Prop :=
  ∀ r H A : ℕ, 1 ≤ r →
    2 * ((A : ℝ) * (1 + 3 * Real.log (((r + 1) * (H + 1) : ℕ) : ℝ) + 3 * r * Real.log 2)) <
        Real.log (w494302 r H A) ∧
      12 * Real.log (((r + 1) * (H + 1) : ℕ) : ℝ) + 12 * r * Real.log 3 + 1 < Real.log (w494302 r H A)

def w486144 : Prop :=
  ∀ (f : ℤ[X]) (H A l₀ : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    w573000 (3 * f.natDegree) (1 / 4) A →
    (∀ S : Finset ℤ, (∀ s ∈ S, ∀ t ∈ S, s ≠ t → (l₀ : ℤ) < |s - t|) →
      ((w503104 f S).map (Int.castRingHom ℚ)).Separable) →
    ∀ m s t : ℕ, w494302 f.natDegree H A ≤ m → l₀ < s → s + l₀ < t →
      (t : ℝ) ≤ (m : ℝ) ^ w042680 f.natDegree A → ¬ (w676905 f m ∧ w676905 f (m + s) ∧ w676905 f (m + t))

open scoped Classical in
def w211900 : Prop :=
  ∀ (P : ℕ → Prop) (η : ℝ) (l₀ M : ℕ), 0 < η → η ≤ 1 / 2 →
    (∀ m s t : ℕ, M ≤ m → l₀ < s → s + l₀ < t → (t : ℝ) ≤ (m : ℝ) ^ η → ¬ (P m ∧ P (m + s) ∧ P (m + t))) →
      ∀ X : ℕ, ({m ∈ Finset.Icc 1 X | P m}.card : ℝ) ≤ (w158403 l₀ M : ℝ) * (X : ℝ) ^ (1 - η)

def w267550 : Prop := w914053 w812922

end w439130.w859866.w451509
