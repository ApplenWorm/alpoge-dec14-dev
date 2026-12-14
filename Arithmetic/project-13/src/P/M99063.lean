import P.M95830
import P.M55115
import P.M07516
import P.M54950

namespace w439130.w906888.w682013.v992012
def w397788 (n : ℕ) : ℕ := 12000 * n * (E.w969710.v533259 n * 530) ^ 2
def w700570 (n m : ℕ) : ℕ := (200 * m ^ 3) ^ w397788 n
end w439130.w906888.w682013.v992012

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 NumberField Module
open w439130.E (w143928 v037641 w524132 w487940)

def w569167 (E C : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  C * (w836812 F + (1 + Real.log (finrank ℚ F)) ^ E)
abbrev v101126 (F : Type) [Field F] [NumberField F] (n U : ℕ) : Type :=
  w535074 F n (U ^ 13) (w618856 F n (U ^ 13)) (w213190 F n)
structure v448086 (F : Type) [Field F] [NumberField F] (n Q V U p j₀ : ℕ) (J t : ℝ) : Prop where
  w118401 : 100 ≤ Q ∧ 0 < n ∧ n ≤ Q ∧ 8 ≤ V ∧ (U : ℝ) ^ 60 ≤ t
  depth : 4 * U ^ 4 ≤ 2 ^ p ∧ 2 ^ p ≤ 8 * U ^ 4 ∧ Q ^ 42 ≤ 2 ^ j₀ ∧ 2 ^ j₀ ≤ 2 * Q ^ 42 ∧ j₀ ≤ Q ^ 2
  count : ∀ r : ℕ, r ≤ 40 * n * v436608 F → Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) ≤ U
  degree : v436608 F ≤ U ∧ w445411 F ≤ t
  size : 4 * w618856 F n (U ^ 13) ≤ V * J ∧ 0 ≤ w740804 F ∧ w836812 F ≤ w848556 F ∧
    (Q : ℝ) ^ 100 * (w740804 F + w848556 F + w213190 F n) ≤ J
  level : 10 ^ 6 * ((w487940 2000 n : ℝ) + 1) ^ 3 ≤ t ∧ t ^ (E.w969710.v533259 n * 530) ≤ J ∧
    5 * (2 * Real.log J + 4) ^ n ≤ √t
open Classical in
def w505684 (p r : ℕ) (J ℓ t : ℝ) : Finset ℝ :=
  insert (t ^ 2) (insert (3 * t ^ 2)
    ((Finset.range (r + 1)).biUnion fun i : ℕ =>
        w140411.w926195 (t ^ 2) p (J - (ℓ + 4 * t ^ 2) * i)))
variable {A : v166225} {n : ℕ}
def w037123 (S : v501792 A n) (V U : ℕ) (J t : ℝ) : w140411 A n :=
  ⟨S, V * J, U, Real.exp (-10 * t), t ^ 2, t, J ^ (11 / 2 : ℝ), 2 ^ (U + 2)⟩
def w997149 (S : v501792 A n) (Q V U j₀ : ℕ) (J t : ℝ) (Ω : v862333 A.F) : v479324 A n where
  S := S
  r := Ω.r
  mon := Ω.mon
  w588876 := Ω.one
  x := 0
  J := J
  Q := Q
  π := Real.exp (-10 * t)
  μ := J ^ 6
  D₀ := J ^ 2
  D₁ := J ^ (5 / 4 : ℝ)
  w922789 := t ^ 2
  w085161 := J / (Q : ℝ) ^ 12 + 3 * t ^ 2
  ρ := ⌊J ^ (1 / 10 : ℝ)⌋₊
  ρ₀ := Q ^ 45 * (w037123 S V U J t).ρ
  ρ₁ := (w037123 S V U J t).ρ
  k := Q ^ 122
  j₀ := j₀
structure v930451 (S₀ : w143928 A.d₀ n) (S : v501792 A n) (b C Q V U p j₀ : ℕ) (J t : ℝ)
    (G : v101126 A.F n U) (Ω : v862333 A.F) :
    Prop where
  par : v448086 A.F n Q V U p j₀ J t
  num : v037641 S₀ b J t
  w641148 : w524132 n b C S₀.c₀ J t
  above : Over S₀ S
  sizes : S₀.sizes = w505684 p G.r (V * J) G.ℓ t
  w771921 : w995773 A 2000

def w250758 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n m : ℕ) (J : ℝ), 0 < n → n ≤ m →
  w569167 (w397788 n) (w700570 n m) F ≤ J →
  (100 * m ^ 3) ^ 13 ≤ w700570 n m ∧ ∃ V U p j₀ t, v448086 F n (100 * m ^ 3) V U p j₀ J t
def w239819 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n Q V U p j₀ : ℕ) (J t : ℝ)
    (G : v101126 F n U),
  v448086 F n Q V U p j₀ J t → (∀ z ∈ w505684 p G.r (V * J) G.ℓ t, t ^ 2 ≤ z ∧ z ≤ 2 * J ∧ z ≤
      V * J / (U : ℝ) ^ 4) ∧
    100 * (n : ℝ) * (w505684 p G.r (V * J) G.ℓ t).card ≤ t ^ 3
def w614892 : Prop := ∀ {A : v166225} {n : ℕ} {S₀ : w143928 A.d₀ n} {S : v501792 A n} {b C Q V U p j₀ : ℕ}
    {J t : ℝ}
  {G : v101126 A.F n U} {Ω : v862333 A.F}, v930451 S₀ S b C Q V U p j₀ J t G Ω →
  t ^ 20 ≤ (S.lam : ℝ) ∧ (S.lam : ℝ) * t ^ 29 ≤ J ^ (1 / 10 : ℝ) ∧ Real.exp (-t) ≤ J⁻¹ ∧
    (Q ^ 100 * V ≤ U ∧ G.r + 1 ≤ U ∧ Ω.r ≤ U) ∧ S.w894435 ≤ J ^ (3 / 5 : ℝ) ∧ 0 ≤ S.w456622 ∧ S.w456622 ≤
        24 * J ^ 5 ∧ S.v159054 ≤ 1 / t ∧
    J ^ 8 ≤ S.card ∧ J ^ (1 / 5 : ℝ) ≤ S.w392597 ∧ (S.w392597 : ℝ) ≤ J ^ (1 / 4 : ℝ) ∧ 11 * n + 20 ≤ t
def w024662 : Prop := ∀ {A : v166225} {n : ℕ} {S₀ : w143928 A.d₀ n} {S : v501792 A n} {b C Q V U p j₀ : ℕ}
    {J t : ℝ}
  {G : v101126 A.F n U} {Ω : v862333 A.F}, v930451 S₀ S b C Q V U p j₀ J t G Ω →
      (w037123 S V U J t).v502187
def w576760 : Prop := ∀ {A : v166225} {n : ℕ} {S₀ : w143928 A.d₀ n} {S : v501792 A n} {b C Q V U p j₀ : ℕ}
    {J t : ℝ}
  {G : v101126 A.F n U} {Ω : v862333 A.F}, v930451 S₀ S b C Q V U p j₀ J t G Ω →
  ∀ z ∈ w505684 p G.r (V * J) G.ℓ t, (w037123 S V U J t).Base z
def w219182 : Prop := ∀ {A : v166225} {n : ℕ} {S₀ : w143928 A.d₀ n} {S : v501792 A n}
    {b C Q V U p j₀ : ℕ} {J t : ℝ}
  {G : v101126 A.F n U} {Ω : v862333 A.F}, v930451 S₀ S b C Q V U p j₀ J t G Ω →
  w077896 (w037123 S V U J t) G (6 * n * (p + 1) ^ n)
def w392542 : Prop := ∀ {A : v166225} {n : ℕ} {S₀ : w143928 A.d₀ n} {S : v501792 A n} {b C Q V U p j₀ : ℕ}
    {J t : ℝ}
  {G : v101126 A.F n U} {Ω : v862333 A.F}, v930451 S₀ S b C Q V U p j₀ J t G Ω →
      (w997149 S Q V U j₀ J t Ω).w306008
def w138634 : Prop := ∀ {A : v166225} {n : ℕ} {S₀ : w143928 A.d₀ n} {S : v501792 A n} {b C Q V U p j₀ : ℕ}
    {J t : ℝ}
  {G : v101126 A.F n U} {Ω : v862333 A.F}, v930451 S₀ S b C Q V U p j₀ J t G Ω →
  (w997149 S Q V U j₀ J t Ω).w939200 ∧ (w997149 S Q V U j₀ J t Ω).w453367
def w175935 : Prop := ∀ (F : Type) [Field F] [NumberField F] (T : w673368) (s : w560388.w816080)
    (m : ℕ) (J : ℝ),
  E.w541061.v724991 T s m → w184612 T → w569167 (w397788 T.n) (w700570 T.n m) F ≤ J →
    w561528 F T s m (w700570 T.n m) J

end w439130.w906888.w682013.v992012
