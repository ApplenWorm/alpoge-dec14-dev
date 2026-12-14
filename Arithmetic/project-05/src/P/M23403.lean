module
public import P.M47958

@[expose] public section

noncomputable section
namespace w439130.w859866
open Polynomial

def w140432 : Prop :=
  ∀ q a : ℕ, 1 ≤ q → a.Coprime q →
    Filter.Tendsto (fun X : ℕ => ({p ∈ Finset.range (X + 1) | p.Prime ∧ p % q = a % q}.card : ℝ) * Real.log X / X)
      Filter.atTop (nhds (1 / (q.totient : ℝ)))

def w266493 (f : ℤ[X]) (z : ℕ) : ℝ := ((v124596 f z).card : ℝ) / (w920495 z).totient

def w641900 (f : ℤ[X]) (l : ℕ) : ℕ :=
  {a ∈ Finset.range (l ^ 2) | (a : ℕ).Coprime l ∧ ¬ (l : ℤ) ^ 2 ∣ f.eval ((a : ℕ) : ℤ)}.card

open scoped Classical in
def w953880 (f : ℤ[X]) (X : ℕ) : ℕ :=
  {p ∈ Finset.range (X + 1) | p.Prime ∧ Squarefree (f.eval ((p : ℕ) : ℤ))}.card

def w003823 : Prop :=
  ∀ (f : ℤ[X]) (z : ℕ),
    w266493 f z = ∏ l ∈ Finset.range (z + 1) with l.Prime, (w641900 f l : ℝ) / (l ^ 2).totient

def w160055 : Prop :=
  w140432 → ∀ (f : ℤ[X]) (z : ℕ),
    Filter.Tendsto (fun X : ℕ =>
        ({p ∈ Finset.range (X + 1) | p.Prime ∧ p % w920495 z ∈ v124596 f z}.card : ℝ) * Real.log X / X)
      Filter.atTop (nhds (w266493 f z))

def w071633 : Prop :=
  w140432 → ∀ (f : ℤ[X]) (η : ℝ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → 0 < η →
    η ≤ 1 / 8 → (∃ C : ℝ, ∀ X : ℕ, (w233150 f X : ℝ) ≤ C * (X : ℝ) ^ (1 - η)) →
      ∃ c : ℝ, Filter.Tendsto (w266493 f) Filter.atTop (nhds c) ∧
        Filter.Tendsto (fun X : ℕ => (w953880 f X : ℝ) * Real.log X / X) Filter.atTop (nhds c)

end w439130.w859866
