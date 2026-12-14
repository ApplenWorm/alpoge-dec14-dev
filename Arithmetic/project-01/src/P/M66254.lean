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
structure w306008 : Prop where
  w883062 : 100 ≤ L.U ∧ 0 < n ∧ 10 * n ≤ L.U
  lam : (L.U : ℝ) ^ 30 ≤ L.S.lam ∧ (L.S.lam : ℝ) ^ 2 / 3 ≤ L.S.κ ∧ L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2
  low : L.U ^ 15 * L.ρ ≤ L.S.w392597 ∧ (L.U : ℝ) ^ 16 * L.top ≤ L.S.w806956 ∧ L.S.v159054 ≤ 1 ∧ 2 * L.U ^ 13 < L.S.pmin
  w194281 : (L.U : ℝ) ^ 60 * (L.S.c₀ * (L.S.w392597 : ℝ) ^ 3) ≤ L.J
  w456622 : (L.U : ℝ) ^ 15 * L.S.w456622 ≤ L.μ₁ ∧ 40 * L.S.w392597 * ((L.U : ℝ) ^ 14 * L.top) / L.S.η ≤ L.μ₁ ∧
    (L.U : ℝ) ^ 15 * L.J ^ 2 ≤ L.μ₁ ∧ (L.U : ℝ) ^ 2 * L.μ₁ < L.S.card
  w987722 : 0 < L.π ∧ L.π ≤ 1 / 1000 ∧ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.w794754 - L.x) ≤ L.π ∧ 0 ≤ L.S.w794754 ∧ 1 ≤ L.N ∧
    ∀ p, 0 ≤ p → p ≤ 300 * L.π → L.U * L.N * L.S.w176568 p ≤ L.ε / 10
  size : (L.U : ℝ) ^ 36 * (L.H + L.x) ≤ L.J ∧ w848556 A.F ≤ L.H ∧ 1 ≤ L.H ∧ L.U ≤ L.x

variable {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
def Lift (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.v129527) (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ) : Prop :=
  ∀ Z, w931289 Z z 0 → ∃ y, A.v011500 L.ρ (D + c * L.h) y ∧ L.S.w710721 Z w a y (c * L.ε) (100 * L.π) (c * L.μ₁)
structure v364617 (z : 𝒜 → ℝ) (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ) : Prop where
  card : Fintype.card 𝒜 ≤ L.N
  w641148 : ∀ α, L.x ≤ z α
  sum : ∑ q, (a q : ℝ) ≤ L.U
  ht : 2 * D ≤ L.top
  w361913 : c ≤ L.U
def Base (z : ℝ) : Prop := ∀ (j : Fin n) (Z : Unit → v936915), w931289 Z (fun _ => z) 0 → ∃ (y : A.M.F) (R : ℕ),
  A.v011500 R (L.h / 2) y ∧ L.S.w710721 Z (fun _ _ : Unit => 1) (Pi.single ((), j) 1) y (L.ε / 2) (100 * L.π) (L.μ₁ / 2)
def v490912 (z : ℝ) : ℕ := ⌊Real.exp (z / 2)⌋₊
def w926195 (x : ℝ) : ℕ → ℝ → Finset ℝ
  | 0, z => {z}
  | p + 1, z => open Classical in w926195 x p (z / 2 + 3 * x) ∪ w926195 x p (z - Real.log (v490912 z))
end w140411

def w286084 {R 𝒜 𝒜' σ σ' : Type} [Zero R] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) : σ ⊕ σ' → 𝒜 ⊕ 𝒜' → R
  | .inl α, .inl l => w α l
  | .inr α, .inr l => w' α l
  | _, _ => 0
def w272303 {σ σ' : Type} {n : ℕ} (a : σ × Fin n → ℝ≥0) (a' : σ' × Fin n → ℝ≥0) : (σ ⊕ σ') × Fin n → ℝ≥0
  | (.inl α, j) => a (α, j)
  | (.inr α, j) => a' (α, j)
def w716267 {r n : ℕ} (T : Finset (Fin r)) (j : ℕ) (q : {I : Finset (Fin r) // I ⊆ T} × Fin n) : ℝ≥0 :=
  if q.1.1.card + (q.2 : ℕ) = j then 1 else 0
def v252340 {r : ℕ} (x : ℝ) (I : Finset (Fin r)) : ℝ := 2 * x * ((r : ℝ) - I.card)

def w453938 : Prop := ∀ {A : v166225} {n : ℕ} (S : v501792 A n) (P : A.w682678) {𝒜 σ 𝒜' σ' : Type} [Fintype 𝒜] [DecidableEq 𝒜]
  [Fintype σ] [DecidableEq σ] [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] (Z : 𝒜 → v936915) (Z' : 𝒜' → v936915)
  (w : σ → 𝒜 → A.v129527) (w' : σ' → 𝒜' → A.v129527) a a' (y y' : A.M.F) (e e' p t : ℝ), P ∈ S.W → (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) →
  S.w557519 P Z w a y e p → S.w557519 P Z' w' a' y' e' p → dist (A.w420401 P (y ⊞₂ y')) (A.w420401 P y ⊞₂ A.w420401 P y') ≤ t →
  S.w557519 P (Sum.elim Z Z') (w286084 w w') (w272303 a a') (y ⊞₂ y') (e + e' + t) p
def v419745 : Prop := ∀ {A : v166225} {n : ℕ} (L : w140411 A n), L.w306008 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] (Z : 𝒜 → v936915) (Z' : 𝒜' → v936915) (φ : (𝒜 → ℤ) → 𝒜' → ℤ) (w : σ → 𝒜 → A.v129527) (w' : σ → 𝒜' → A.v129527)
  (a : σ × Fin n → ℝ≥0) (y : A.M.F) (g : w354531) (k : ℝ≥0) (D e m : ℝ), 0 < k → A.w152852 y → A.D y ≤ k * D →
  L.S.w710721 Z w (k • a) y (k * e) (90 * L.π) m → L.S.w889322 Z L.π → (∀ α, Loc (Z α)) → w932892 (w060389 g (v987712 φ Z)) Z' L.π →
  w673423 φ w' w → Fintype.card 𝒜' ≤ L.N → ∑ q, (a q : ℝ) ≤ L.U →
  ∃ y', A.v011500 L.ρ D y' ∧ L.S.w710721 Z' w' a y' (e + L.ε / 2) (100 * L.π) m
def w777329 : Prop := ∀ {A : v166225} {n : ℕ} (L : w140411 A n), L.w306008 → (∀ z, L.x ≤ z → L.Base z → ∀ j, L.Lift (fun _ : Unit => z) (fun _ _ : Unit => 1)
    (Pi.single ((), j) 1) 0 1) ∧ ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.v129527),
  ((∀ P, w999350 P w) → L.Lift z w 0 0 0) ∧ ∀ (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ), L.Lift z w a D c →
    (∀ D' c', D + c * L.h ≤ D' + (c' : ℕ) * L.h → c ≤ c' → L.Lift z w a D' c') ∧
    (∀ {τ : Type} [Fintype τ] (f : τ → σ), Function.Injective f → (∀ q, q.1 ∉ Set.range f → a q = 0) →
      L.Lift z (w ∘ f) (fun q => a (f q.1, q.2)) D c) ∧
    ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜 → 𝒜') (z' : 𝒜' → ℝ) (w' : σ → 𝒜' → A.v129527), Function.Injective f →
      z' ∘ f = z → (∀ α v, v489398 w' α v = v489398 w α (v ∘ f)) → L.Lift z' w' a D c
def w700974 : Prop := ∀ {A : v166225} {n : ℕ} (L : w140411 A n), L.w306008 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' σ' : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] (z : 𝒜 → ℝ) (z' : 𝒜' → ℝ) (w : σ → 𝒜 → A.v129527) (w' : σ' → 𝒜' → A.v129527) a a'
  (D D' : ℝ) (c c' : ℕ), 0 ≤ D → 0 ≤ D' → L.v364617 (Sum.elim z z') (w272303 a a') (D + D') (c + c') → L.Lift z w a D c →
  L.Lift z' w' a' D' c' → L.Lift (Sum.elim z z') (w286084 w w') (w272303 a a') (D + D') (c + c' + 1)
def w320664 : Prop := ∀ {A : v166225} {n : ℕ} (L : w140411 A n), L.w306008 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (z z' : 𝒜 → ℝ) (w : σ → 𝒜 → A.v129527)
  (a : (σ ⊕ σ) × Fin n → ℝ≥0) (s : A.v129527) (D : ℝ) (c : ℕ), L.v364617 (Sum.elim z z') a D c → (∀ α, z' α + 2 * L.x ≤ z α) →
  (∀ α, w004246 (fun j => a (.inl α, j)) fun j => a (.inr α, j)) → w168457 s ≤ L.H → (∀ v : ℤ, |v| ≤ L.U ^ 13 → s ≠ v) →
  L.Lift (Sum.elim z z') (w286084 w w) a D c →
  L.Lift (Sum.elim z z') (w025540 Sum.inl Sum.inr (fun _ => s) (w286084 w w)) a D (c + 1)
def w312431 : Prop := ∀ {X : Type} [MetricSpace X] [w903466 X] [v767560 X] (y z : X) (r e : ℝ), w225675 z = r → dist y z ≤ e →
  0 < r → 2 * e ≤ r → dist ((2 : ℝ≥0)⁻¹ • y) z ≤ r - w225675 y / 2 + e ^ 2 / r
def w597945 : Prop := ∀ {A : v166225} {n : ℕ} (L : w140411 A n), L.w306008 → ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (z z' : 𝒜 → ℝ) (w : 𝒜 → A.v129527) (j : Fin n)
  (u : ℕ) (D : ℝ) (c : ℕ), L.v364617 (Sum.elim z z') (w685963 j) D c → (∀ α, z' α + 2 * L.x ≤ z α) → 0 < u →
  Real.log u ≤ L.J → L.Lift (Sum.elim z z') (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0)) (w685963 j) D c →
  L.Lift (Sum.elim z z') (fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => u * w l)) (w685963 j)
    (D + L.κ₁ * Real.log u) (c + 1)
def w485928 : Prop := ∀ {A : v166225} {n : ℕ} (L : w140411 A n), L.w306008 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {σ' : Type} [Fintype σ']
  [DecidableEq σ'] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.v129527) (w' : σ' → 𝒜 → A.v129527) (a : (σ ⊕ σ') × Fin n → ℝ≥0) (k : σ' → 𝒜 → ℤ)
  (D : ℝ) (c : ℕ), L.v364617 z a D c → Fintype.card σ' ≤ L.U → (∀ α β, v489398 w α (k β) = 0) →
  (Matrix.of fun β β' => v489398 w' β (k β')).det ≠ 0 → w370835 (Matrix.of fun β β' => v489398 w' β (k β')).det ≤ L.J ^ 2 →
  (∀ β l, |(k β l : ℝ)| * Real.exp (3 * L.x) ≤ Real.exp (z l)) → L.Lift z (Sum.elim w w') a D c →
  L.Lift z w (fun q => a (.inl q.1, q.2)) D (c + 1)
def w224037 : Prop := ∀ {A : v166225} {n : ℕ} (L : w140411 A n), L.w306008 → ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (z z₁ : 𝒜 → ℝ) (w : 𝒜 → A.v129527)
  (a : Unit × Fin n → ℝ≥0) (u : ℕ) (D : ℝ) (c : ℕ), L.v364617 (Sum.elim z₁ fun α => z α - Real.log u) a D c → 0 < u →
  (∀ α, Real.log u + L.x ≤ z₁ α ∧ z₁ α + L.x ≤ z α) →
  L.Lift (Sum.elim z₁ fun α => z α - Real.log u) (fun _ => Sum.elim w fun l => u * w l) a D c →
  L.Lift z (fun _ => w) a D (c + 1)

section Generators
variable {A : v166225} {n : ℕ} (L : w140411 A n) (G : v593376 A.F n (L.U ^ 13) L.H)
def w140411.w878862 (z : ℝ) (j : Fin n) (D : ℝ) (c : ℕ) : Prop :=
  L.Lift (fun I => z + v252340 L.x I) (fun _ : Unit => w733528 G.s ∅) (Pi.single ((), j) 1) D c
def w140411.w624524 (p : ℕ) : Prop := 2 * 2 ^ G.r ≤ L.N ∧ 30 * (G.r + 1) ^ n * (p + 1) ^ n ≤ L.U
end Generators

def w969351 : Prop := ∀ {A : v166225} {n : ℕ} (L : w140411 A n), L.w306008 → ∀ (G : v593376 A.F n (L.U ^ 13) L.H), L.w624524 G 0 →
  ∀ (T : Finset (Fin G.r)) (j : ℕ) (z : ℝ), j < n → L.x ≤ z → (∀ c : ℕ, c ≤ T.card → L.Base (z + 2 * L.x * c)) →
  L.Lift (fun I : {I // I ⊆ T} => z + 2 * L.x * ((T.card : ℝ) - I.1.card)) (fun I I' : {I // I ⊆ T} => w733528 G.s I.1 I'.1)
    (w716267 T j) 0 (3 * (T.card + 1) ^ (j + 1) - 2)
def w249745 : Prop := ∀ {A : v166225} {n : ℕ} (L : w140411 A n), L.w306008 → ∀ (G : v593376 A.F n (L.U ^ 13) L.H), L.w624524 G 0 →
  ∀ (z : ℝ) (j : Fin n), L.H + 3 * L.x ≤ z → (∀ c : ℕ, c ≤ G.r → L.Base (z + 2 * L.x * c)) →
  L.w878862 G z j 0 (3 * (G.r + 1) ^ n)
def w450457 : Prop := ∀ {A : v166225} {n : ℕ} (L : w140411 A n), L.w306008 → ∀ (G : v593376 A.F n (L.U ^ 13) L.H), L.w624524 G 0 →
  ∀ (z : ℝ) (j : Fin n) (c c' : ℕ), 10 * L.x ≤ z → z ≤ 2 * L.J → c + c' + 5 ≤ L.U →
  L.w878862 G (z / 2 + 3 * L.x) j (((j : ℕ) + 1) * L.κ₁ * (z / 2 + 3 * L.x)) c →
  (∀ i : Fin n, (i : ℕ) + 1 = j → L.w878862 G (z - Real.log (w140411.v490912 z)) i
    (((i : ℕ) + 1) * L.κ₁ * (z - Real.log (w140411.v490912 z))) c') →
  L.w878862 G z j (((j : ℕ) + 1) * L.κ₁ * z) (c + c' + 5)
def w481586 : Prop := ∀ {A : v166225} {n : ℕ} (L : w140411 A n), L.w306008 → ∀ (G : v593376 A.F n (L.U ^ 13) L.H) (p : ℕ), L.w624524 G p →
  ∀ (z : ℝ) (j : Fin n), 2 ^ p * (L.H + 10 * L.x) ≤ z → z ≤ 2 * L.J →
  (∀ z' ∈ w140411.w926195 L.x p z, ∀ c : ℕ, c ≤ G.r → L.Base (z' + 2 * L.x * c)) → L.w878862 G z j (((j : ℕ) + 1) * L.κ₁ * z) L.U
def w992968 : Prop := ∀ (x : ℝ) (p : ℕ) (z : ℝ), 1 ≤ x → 0 ≤ z → (w140411.w926195 x p z).card ≤ 2 ^ p ∧
  ∀ z' ∈ w140411.w926195 x p z, z / 2 ^ p ≤ z' ∧ z' ≤ z / 2 ^ p + 6 * x

end w439130.w906888.w682013
