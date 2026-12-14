module
public import P.M34241

@[expose] public section

noncomputable section
namespace w439130.w859866
open Polynomial

def w042680 (r : ℕ) (A : ℝ) : ℝ := 1 / (8 * r * (|A| + 1))

def w751630 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ l₀ : ℕ, ∀ S : Finset ℤ,
    (∀ s ∈ S, ∀ t ∈ S, s ≠ t → (l₀ : ℤ) < |s - t|) → ((w503104 f S).map (Int.castRingHom ℚ)).Separable

def w674306 : Prop := ∀ (f : ℤ[X]) (S : Finset ℤ), (w503104 f S).natDegree = S.card * f.natDegree

def w436178 : Prop :=
  ∀ (f : ℤ[X]) (S : Finset ℤ) (m : ℤ), (w503104 f S).eval m = ∏ s ∈ S, f.eval (m + s)

def w642867 : Prop :=
  ∀ (f : ℤ[X]) (J : ℕ), ∃ C : ℝ, ∀ (S : Finset ℤ) (W : ℕ), S.card ≤ J → (∀ s ∈ S, |s| ≤ W) →
    ∀ i, Real.log (max 1 |((w503104 f S).coeff i : ℝ)|) ≤ C + J * f.natDegree * Real.log (1 + W)

def w231430 : Prop := ∀ (g : ℤ[X]) (a : ℤ), w387988.w808530 g a 1 = g.eval a

def w361257 : Prop :=
  ∀ (J : ℕ) (x : Fin J → ℤ) (p : Fin J → ℕ), (∀ i, (p i).Prime) → (∀ i, x i ≠ 0) → (∀ i, (p i : ℤ) ^ 2 ∣ x i) →
    w351061.w856042 (∏ i, x i).natAbs * ∏ i, p i ≤ (∏ i, x i).natAbs

def w845796 : Prop :=
  ∀ (f : ℤ[X]) (A : ℝ) (l₀ : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree →
    w573000 (3 * f.natDegree) (1 / 4) A →
    (∀ S : Finset ℤ, (∀ s ∈ S, ∀ t ∈ S, s ≠ t → (l₀ : ℤ) < |s - t|) →
      ((w503104 f S).map (Int.castRingHom ℚ)).Separable) →
    ∃ M : ℕ, ∀ m s t : ℕ, M ≤ m → l₀ < s → s + l₀ < t → (t : ℝ) ≤ (m : ℝ) ^ w042680 f.natDegree A →
      ¬ (w676905 f m ∧ w676905 f (m + s) ∧ w676905 f (m + t))

end w439130.w859866
