module
public import P.M50495

@[expose] public section

noncomputable section
namespace w439130.w979832.w569116
open Polynomial Matrix

def w634884 : Prop := ∀ (r : ℕ) (G H : ℚ[X][X]), Irreducible G → ¬ G ∣ H → w384671 G r →
  w384671 H r → {p : ℚ × ℚ | G.evalEval p.1 p.2 = 0 ∧ H.evalEval p.1 p.2 = 0}.encard ≤ (2 * r ^ 3 : ℕ)

def w609423 : Prop := ∀ (m N : ℕ) (M : Matrix (Fin m) (Fin N) ℤ) (A : ℝ), 1 ≤ A → (∀ i k, |(M i k : ℝ)| ≤ A) →
  (∃ v : Fin N → ℚ, v ≠ 0 ∧ (M.map (Int.cast : ℤ → ℚ)) *ᵥ v = 0) →
    ∃ w : Fin N → ℤ, w ≠ 0 ∧ M *ᵥ w = 0 ∧ ∀ k, |(w k : ℝ)| ≤ (N.factorial : ℝ) * A ^ N

def w239374 (r : ℕ) : ℕ := 16 * r ^ 3 + ((r + 1) ^ 2).factorial + 2 * r * (r + 1) ^ 2

def w293232 : Prop := ∀ (r : ℕ) (G : ℚ[X][X]) (X : ℝ), Irreducible G → w384671 G r → 1 ≤ X →
  (w239374 r : ℝ) < (w856513 G X).ncard → ∃ c : ℚ, c ≠ 0 ∧
    w605086 (C (C c) * G) (w239374 r * (X + 1) ^ w239374 r)

def w237508 : Prop := ∀ G : ℚ[X][X], Irreducible G → 0 < G.natDegree →
  ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (t y : K), w387988.w897473.w887255 G t y

def w439285 : Prop := ∀ (G : ℚ[X][X]) (K : Type) [Field K] [Algebra ℚ K] (t y : K),
  w480661 G → w387988.w897473.w887255 G t y → ∀ x : K, IsAlgebraic ℚ x → ∃ c : ℚ, algebraMap ℚ K c = x

def w634575 : Prop := ∀ (G : ℚ[X][X]) (K : Type) [Field K] [Algebra ℚ K] (t y : K),
  w387988.w897473.w887255 G t y → (∀ x : K, IsAlgebraic ℚ x → ∃ c : ℚ, algebraMap ℚ K c = x) →
    w387988.w897473.w030724 ℚ K

def w674524 : Prop := ∀ G : ℚ[X][X], w480661 G → Irreducible G

def w287026 : Prop := ∀ r : ℕ, ∃ B : ℕ, ∀ G : ℚ[X][X], Irreducible G → w384671 G r →
  (∃ g, 2 ≤ g ∧ w782387 G g) → {p : ℤ × ℤ | G.evalEval (p.1 : ℚ) (p.2 : ℚ) = 0}.encard ≤ B

def w780355 : Prop := ∀ (r : ℕ) (A δ : ℝ), 0 < δ → ∃ J₀ : ℝ, ∀ J, J₀ ≤ J →
  ∀ (G : ℚ[X][X]) (K : Type) [Field K] [Algebra ℚ K] (t y : K), w384671 G r →
    w605086 G (Real.exp (A * J)) → w387988.w897473.w887255 G t y → w387988.w897473.w030724 ℚ K →
      w387988.w897473.w236986 ℚ K = 0 → w907444 G r → ((w856513 G (Real.exp J)).ncard : ℝ) ≤ Real.exp (δ * J)

def w087334 : Prop := ∀ (r : ℕ) (A δ : ℝ), 0 < δ → ∃ J₀ : ℝ, ∀ J, J₀ ≤ J →
  ∀ (G : ℚ[X][X]) (K : Type) [Field K] [Algebra ℚ K] (t y : K), w384671 G r →
    w605086 G (Real.exp (A * J)) → w387988.w897473.w887255 G t y → w387988.w897473.w030724 ℚ K →
      w387988.w897473.w236986 ℚ K = 1 → ((w856513 G (Real.exp J)).ncard : ℝ) ≤ Real.exp (δ * J)

def w252413 : Prop := ∀ (G : ℚ[X][X]) (a b x y : ℚ), (shift G a b).evalEval x y = G.evalEval (x + a) (y + b)

def w418830 : Prop := ∀ (G : ℚ[X][X]) (a b : ℚ) (r : ℕ), w384671 G r → w384671 (shift G a b) r

def w060376 : Prop := ∀ (G : ℚ[X][X]) (a b : ℚ), w480661 G → w480661 (shift G a b)

def w073015 : Prop := ∀ (G : ℚ[X][X]) (a b : ℚ) (g : ℕ), w782387 G g → w782387 (shift G a b) g

def w065490 : Prop := ∀ (r : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℝ, ∀ (G : ℚ[X][X]) (X : ℝ), w480661 G →
  w384671 G r → w907444 G r → 1 ≤ X → ((w856513 G X).ncard : ℝ) ≤ C * X ^ ε

def w252563 : Prop := ∀ (r : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℝ, ∀ (G : ℚ[X][X]) (a b : ℤ) (N : ℝ),
  w480661 G → w384671 G r → (∃ g, 1 ≤ g ∧ w782387 G g) → 1 ≤ N →
    ((w337788 G a b N).ncard : ℝ) ≤ C * N ^ ε

def w584875 : Prop :=
  w674524 → w237508 → w439285 → w634575 →
    ∀ G : ℚ[X][X], w480661 G → 0 < G.natDegree → ∃ g, w782387 G g

def w003660 : Prop := w634884 → w609423 → w293232

def w888252 : Prop := w387988.w897473.w944194 → w287026

def w853494 : Prop := w674524 → (∀ G : ℚ[X][X], w480661 G → 0 < G.natDegree → ∃ g, w782387 G g) →
  w293232 → w287026 → w780355 → w087334 → w065490

def w484549 : Prop := w674524 → w252413 → w418830 → w060376 → w073015 →
  w293232 → w287026 → w087334 → w252563

end w439130.w979832.w569116
