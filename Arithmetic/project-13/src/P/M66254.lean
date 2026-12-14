import P.M43251

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E (v936915 w931289 w932892 w060389 w395727)
open w439130.E.w816080 (v987712 w628006 v405171)

structure w140411 (A : v166225) (n : ℕ) where
  S : v501792 A n
  J : ℝ
  U : ℕ
  π : ℝ
  x : ℝ
  H : ℝ
  μ₁ : ℝ
  N : ℕ

namespace w140411
variable {A : v166225} {n : ℕ} (L : w140411 A n)
def ε : ℝ := L.S.lam / (L.U : ℝ) ^ 5
def ρ : ℕ := ⌈(L.U : ℝ) ^ 9 * L.S.lam⌉₊
def h : ℝ := (L.S.lam : ℝ) ^ 2 * L.J / (L.U : ℝ) ^ 3
def κ₁ : ℝ := L.S.κ + (L.S.lam : ℝ) ^ 2 / L.U
def top : ℝ := L.U * (L.S.lam : ℝ) ^ 2 * L.J

variable {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
def Lift (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.v129527) (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ) : Prop :=
  ∀ Z, w931289 Z z 0 → ∃ y, A.v011500 L.ρ (D + c * L.h) y ∧
      L.S.w710721 Z w a y (c * L.ε) (100 * L.π) (c * L.μ₁)
structure v364617 (z : 𝒜 → ℝ) (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ) : Prop where
  card : Fintype.card 𝒜 ≤ L.N
  w641148 : ∀ α, L.x ≤ z α
  sum : ∑ q, (a q : ℝ) ≤ L.U
  ht : 2 * D ≤ L.top
  w361913 : c ≤ L.U
def Base (z : ℝ) : Prop := ∀ (j : Fin n) (Z : Unit → v936915), w931289 Z (fun _ => z) 0 →
    ∃ (y : A.M.F) (R : ℕ),
  A.v011500 R (L.h / 2) y ∧ L.S.w710721 Z (fun _ _ : Unit => 1) (Pi.single ((), j) 1) y (L.ε / 2)
      (100 * L.π) (L.μ₁ / 2)
def v490912 (z : ℝ) : ℕ := ⌊Real.exp (z / 2)⌋₊
def w926195 (x : ℝ) : ℕ → ℝ → Finset ℝ
  | 0, z => {z}
  | p + 1, z => open Classical in w926195 x p (z / 2 + 3 * x) ∪ w926195 x p (z - Real.log (v490912 z))
end w140411

def w286084 {R 𝒜 𝒜' σ σ' : Type} [Zero R] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) : σ ⊕ σ' → 𝒜 ⊕ 𝒜' → R
  | .inl α, .inl l => w α l
  | .inr α, .inr l => w' α l
  | _, _ => 0
def w272303 {σ σ' : Type} {n : ℕ} (a : σ × Fin n → ℝ≥0) (a' : σ' × Fin n → ℝ≥0) :
    (σ ⊕ σ') × Fin n → ℝ≥0
  | (.inl α, j) => a (α, j)
  | (.inr α, j) => a' (α, j)
def v252340 {r : ℕ} (x : ℝ) (I : Finset (Fin r)) : ℝ := 2 * x * ((r : ℝ) - I.card)

def w453938 : Prop := ∀ {A : v166225} {n : ℕ} (S : v501792 A n) (P : A.w682678) {𝒜 σ 𝒜' σ' : Type}
    [Fintype 𝒜] [DecidableEq 𝒜]
  [Fintype σ] [DecidableEq σ] [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ']
      (Z : 𝒜 → v936915) (Z' : 𝒜' → v936915)
  (w : σ → 𝒜 → A.v129527) (w' : σ' → 𝒜' → A.v129527) a a' (y y' : A.M.F) (e e' p t : ℝ), P ∈ S.W →
      (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) →
  S.w557519 P Z w a y e p → S.w557519 P Z' w' a' y' e' p →
      dist (A.w420401 P (y ⊞₂ y')) (A.w420401 P y ⊞₂ A.w420401 P y') ≤ t →
  S.w557519 P (Sum.elim Z Z') (w286084 w w') (w272303 a a') (y ⊞₂ y') (e + e' + t) p
def w312431 : Prop := ∀ {X : Type} [MetricSpace X] [w903466 X] [v767560 X] (y z : X) (r e : ℝ),
    w225675 z = r → dist y z ≤ e →
  0 < r → 2 * e ≤ r → dist ((2 : ℝ≥0)⁻¹ • y) z ≤ r - w225675 y / 2 + e ^ 2 / r

def w992968 : Prop := ∀ (x : ℝ) (p : ℕ) (z : ℝ), 1 ≤ x → 0 ≤ z →
    (w140411.w926195 x p z).card ≤ 2 ^ p ∧
  ∀ z' ∈ w140411.w926195 x p z, z / 2 ^ p ≤ z' ∧ z' ≤ z / 2 ^ p + 6 * x

end w439130.w906888.w682013
