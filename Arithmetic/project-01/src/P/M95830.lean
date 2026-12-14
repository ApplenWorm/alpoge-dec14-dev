import P.M24454

namespace w439130.w906888.w682013
def w621397 (m : ℕ) : ℕ := (200 * m ^ 3) ^ (6000 * m * E.w468998 2000 m ^ 2)
end w439130.w906888.w682013

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013
open w357961 w357961.w075803 NumberField
open w439130.E (w143928 v037641 w524132 w487940 w468998)

structure v448086 (F : Type) [Field F] [NumberField F] (n Q U p j₀ : ℕ) (J t : ℝ) : Prop where
  w118401 : 100 ≤ Q ∧ 0 < n ∧ n ≤ Q ∧ Q ^ 100 ≤ U ∧ (U : ℝ) ^ 60 ≤ t
  depth : 4 * U ^ 4 ≤ 2 ^ p ∧ 2 ^ p ≤ 8 * U ^ 4 ∧ Q ^ 42 ≤ 2 ^ j₀ ∧ 2 ^ j₀ ≤ 2 * Q ^ 42 ∧ j₀ ≤ Q ^ 2
  count : ∀ r : ℕ, (r : ℝ) ≤ 20 * n ^ 2 * (1 + Real.log (Module.finrank ℚ F)) → 30 * (r + 1) ^ n * (p + 1) ^ n ≤ U
  size : (U : ℝ) ^ 36 * (w346458 F n (U ^ 13) + t ^ 2) ≤ J ∧ w848556 F ≤ w346458 F n (U ^ 13) ∧
    1 ≤ w346458 F n (U ^ 13) ∧ w836812 F ≤ J
  level : 10 ^ 6 * ((w487940 2000 n : ℝ) + 1) ^ 3 ≤ t ∧ t ^ w468998 2000 n ≤ J ∧ Real.log J ≤ t
def w954045 (Q r : ℕ) (J t : ℝ) : ℝ := J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + 2 * t ^ 2 * r
open Classical in
def w505684 (Q p r : ℕ) (J t : ℝ) : Finset ℝ :=
  insert (t ^ 2 + 2 * t ^ 2 * r) ((Finset.range (Q ^ 13 + 2)).biUnion fun i : ℕ =>
    (w140411.w926195 (t ^ 2) p (w954045 Q r J t + i * (J / (Q : ℝ) ^ 13))).biUnion fun z =>
      (Finset.range (r + 1)).image fun c : ℕ => z + 2 * t ^ 2 * c)
variable {A : v166225} {n : ℕ}
structure Over (S₀ : w143928 A.d₀ n) (S : v501792 A n) : Prop where
  mem : ∀ P ∈ S.W, P.1 ∈ S₀.W
  card : S₀.W.card - 3 * w836812 A.F ≤ S.card
  eq : S.c₀ = 2000 ∧ S.pmin = S₀.pmin ∧ S.w794754 = S₀.w794754 ∧ S.lam = S₀.lam ∧ S.κ = S₀.κ' ∧ S.w392597 = S₀.w392597 ∧ S.w806956 = S₀.w806956 ∧ S.η = S₀.η
  zeta : S.ζ = S₀.ζ'
def w037123 (S : v501792 A n) (U r : ℕ) (J t : ℝ) : w140411 A n :=
  ⟨S, J, U, Real.exp (-10 * t), t ^ 2, w346458 A.F n (U ^ 13), J ^ (11 / 2 : ℝ), 2 * 2 ^ r⟩
def w997149 (S : v501792 A n) (Q U j₀ : ℕ) (J t : ℝ) (G : v593376 A.F n (U ^ 13) (w346458 A.F n (U ^ 13))) : v479324 A n where
  S := S
  r := G.r
  s := G.s
  x := t ^ 2
  J := J
  Q := Q
  π := Real.exp (-10 * t)
  μ := J ^ 6
  D₀ := J ^ 2
  D₁ := J ^ (5 / 4 : ℝ)
  w922789 := t ^ 2
  w085161 := w954045 Q G.r J t
  ρ := ⌊J ^ (1 / 10 : ℝ)⌋₊
  ρ₀ := Q ^ 45 * (w037123 S U G.r J t).ρ
  ρ₁ := (w037123 S U G.r J t).ρ
  k := Q ^ 122
  j₀ := j₀
structure v930451 (S₀ : w143928 A.d₀ n) (S : v501792 A n) (b C Q U p j₀ r : ℕ) (J t : ℝ) : Prop where
  par : v448086 A.F n Q U p j₀ J t
  num : v037641 S₀ b J t
  w641148 : w524132 n b C S₀.c₀ J t
  above : Over S₀ S
  sizes : S₀.sizes = w505684 Q p r J t
  count : 30 * (r + 1) ^ n * (p + 1) ^ n ≤ U

def w239819 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n Q U p j₀ r : ℕ) (J t : ℝ), v448086 F n Q U p j₀ J t →
  30 * (r + 1) ^ n * (p + 1) ^ n ≤ U → (∀ z ∈ w505684 Q p r J t, t ^ 2 ≤ z ∧ z ≤ 2 * J ∧ z ≤ J / (U : ℝ) ^ 4) ∧
    100 * (n : ℝ) * (w505684 Q p r J t).card ≤ t ^ 3
def w965798 : Prop := ∀ {A : v166225} {n : ℕ} (S₀ : w143928 A.d₀ n) (ξ : ∀ P : Nat.Primes, w672285 (p := P) (A.A₀.res P) n),
  v602443 A 2000 → 0 ≤ S₀.κ' → (∀ P ∈ S₀.W, w565755 (S₀.ζ' P) (ξ P) S₀.κ' S₀.lam) → ∃ S : v501792 A n, Over S₀ S
def w614892 : Prop := ∀ {A : v166225} {n : ℕ} (S₀ : w143928 A.d₀ n) (S : v501792 A n) (b C Q U p j₀ r : ℕ) (J t : ℝ),
  v930451 S₀ S b C Q U p j₀ r J t → t ^ 20 ≤ (S.lam : ℝ) ∧ (S.lam : ℝ) * t ^ 29 ≤ J ^ (1 / 10 : ℝ) ∧ Real.exp (-t) ≤ J⁻¹ ∧
    r + 1 ≤ U ∧ S.w894435 ≤ J ^ (3 / 5 : ℝ) ∧ 0 ≤ S.w456622 ∧ S.w456622 ≤ 24 * J ^ 5 ∧ S.v159054 ≤ 1 / t ∧ J ^ 8 ≤ S.card ∧
    J ^ (1 / 5 : ℝ) ≤ S.w392597 ∧ (S.w392597 : ℝ) ≤ J ^ (1 / 4 : ℝ) ∧ 11 * n + 20 ≤ t
def w698160 : Prop := ∀ {A : v166225} {n : ℕ} (S₀ : w143928 A.d₀ n) (S : v501792 A n) (b C Q U p j₀ r : ℕ) (J t : ℝ),
  v930451 S₀ S b C Q U p j₀ r J t → (w037123 S U r J t).w306008
def w576760 : Prop := ∀ {A : v166225} {n : ℕ} (S₀ : w143928 A.d₀ n) (S : v501792 A n) (b C Q U p j₀ r : ℕ) (J t : ℝ),
  v930451 S₀ S b C Q U p j₀ r J t → ∀ z ∈ w505684 Q p r J t, (w037123 S U r J t).Base z
def w392542 : Prop := ∀ {A : v166225} {n : ℕ} (S₀ : w143928 A.d₀ n) (S : v501792 A n) (b C Q U p j₀ : ℕ) (J t : ℝ)
  (G : v593376 A.F n (U ^ 13) (w346458 A.F n (U ^ 13))), v930451 S₀ S b C Q U p j₀ G.r J t → (w997149 S Q U j₀ J t G).w306008
def w138634 : Prop := ∀ {A : v166225} {n : ℕ} (S₀ : w143928 A.d₀ n) (S : v501792 A n) (b C Q U p j₀ : ℕ) (J t : ℝ)
  (G : v593376 A.F n (U ^ 13) (w346458 A.F n (U ^ 13))), v930451 S₀ S b C Q U p j₀ G.r J t →
  (w997149 S Q U j₀ J t G).w939200 ∧ (w997149 S Q U j₀ J t G).w453367

end w439130.w906888.w682013
