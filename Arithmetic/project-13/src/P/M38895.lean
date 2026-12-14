import P.M64368
import P.M71116
import P.M11504
import P.M47063

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888
open w357961 w357961.w075803 w903466
open w357961.w560388 (v645707 v741353 w623087 w287216)

variable {p : ℕ} [Fact p.Prime] [NeZero p]

def w672285 (W : w080701.w630197 p) (n : ℕ) : Type 1 :=
  ∀ {A σ : Type} [Fintype A] [Fintype σ], (A → w131897 → ZMod (p ^ n)) → Matrix σ A (v608917 p) →
      (σ × Fin n → ℝ≥0) → W.M.F

def w012146 {A σ : Type} (w : Matrix σ A (v608917 p)) : Prop :=
  LinearIndependent (w080701.w702044 p) fun α l => (w α l).coeff 0

def w771942 {A σ B : Type} [Fintype B] [DecidableEq σ] (top bot : B → σ) (s : v608917 p)
    (w : Matrix σ A (v608917 p)) :
    Matrix σ A (v608917 p) := fun α l => w α l + ∑ β, if top β = α then s * w (bot β) l else 0

def w685963 {n : ℕ} (j : Fin n) : Bool × Fin n → ℝ≥0 := fun x =>
  if x.1 then (if (x.2 : ℕ) + 1 = j then 1 else 0) else if x.2 = j then 1 else 0

def w356867 (s : v608917 p) : OnePoint (w080701.w702044 p) := (s.coeff 0 : w080701.w702044 p)

variable {W : w080701.w630197 p} {n : ℕ}

structure w970193 (ζ : w745122 W n) (ξ : w672285 W n) (κ : ℝ) : Prop where
  base : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ n)) a,
      w369767 (fun ω α => E α ω) →
    ξ E 1 a = ζ E a
  pull : ∀ {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype σ]
    (Z : A' → w131897 → ZMod (p ^ n)) (L : Matrix A A' ℤ) (w : Matrix σ A (v608917 p)) a,
        w369767 (fun ω α => Z α ω) →
    w369767 (fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) → w012146 w →
    ξ (fun α ω => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) w a =
        ξ Z (w * L.map (Int.cast : ℤ → v608917 p)) a
  w163620 : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → w131897 → ZMod (p ^ n))
      (w : Matrix σ A (v608917 p)) a
    (g : w354531), w369767 (fun ω α => Z α ω) → w012146 w → g • ξ Z w a = ξ (fun α => w205776 g (Z α)) w a
  add : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → w131897 → ZMod (p ^ n))
      (w : Matrix σ A (v608917 p)) a b,
    w369767 (fun ω α => Z α ω) → w012146 w → ξ Z w (a + b) = ξ Z w a ⊞₂ ξ Z w b
  smul : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → w131897 → ZMod (p ^ n))
      (w : Matrix σ A (v608917 p))
    (t : ℝ≥0) a, w369767 (fun ω α => Z α ω) → w012146 w → ξ Z w (t • a) = t • ξ Z w a
  gram : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
      (Z : A → w131897 → ZMod (p ^ n))
    (w : Matrix σ A (v608917 p)) a b, w369767 (fun ω α => Z α ω) → w012146 w →
    w530770 (ξ Z w a) (ξ Z w b) = ∑ x, ∑ y, (a x : ℝ) * w075803.v376252 σ n κ x y * b y
  sub : ∀ {A σ τ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [Fintype τ]
      (Z : A → w131897 → ZMod (p ^ n))
    (w : Matrix σ A (v608917 p)) (i : τ ↪ σ) a, w369767 (fun ω α => Z α ω) → w012146 w →
        (∀ q, q.1 ∉ Set.range i → a q = 0) →
    ξ Z w a = ξ Z (w.submatrix i id) fun q => a (i q.1, q.2)
  normal : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → w131897 → ZMod (p ^ n))
      (w : Matrix σ A (v608917 p)) a,
    w369767 (fun ω α => Z α ω) → w012146 w → v645707 (ξ Z w a)
  unit : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → w131897 → ZMod (p ^ n))
      (w : Matrix σ A (v608917 p)) a
    (u : σ → v608917 p), w369767 (fun ω α => Z α ω) → w012146 w → (∀ α, IsUnit (u α)) →
    ξ Z (Matrix.of fun α l => u α * w α l) a = ξ Z w a
  w381272 : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
      (Z : A → w131897 → ZMod (p ^ n))
    (w : Matrix σ A (v608917 p)) a (α γ : σ) (i : ℕ) (χ : v608917 p), α ≠ γ → w369767 (fun ω α => Z α ω) →
        w012146 w →
    (∀ m, w499190 (fun j => a (α, j)) (m + i) ≤ w499190 (fun j => a (γ, j)) m) →
    ξ Z (w.updateRow α (w α + ((p : v608917 p) ^ i * χ) • w γ)) a = ξ Z w a

def w230630 (ξ : w672285 W n) (l : ℝ≥0) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z Z' : A → w131897 → ZMod (p ^ n))
      (w : Matrix σ A (v608917 p)) a,
    w369767 (fun ω α => Z α ω) → w369767 (fun ω α => Z' α ω) → w012146 w →
    dist (ξ Z w a) (ξ Z' w a) ≤ 4 * (l * n * ∑ x, (a x : ℝ)) * ∑ α,
        √(w080701.H fun ω => Z α ω - Z' α ω)

def w369569 (ξ : w672285 W n) (κ : ℝ) : Prop :=
  ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → w131897 → ZMod (p ^ n)) (w : Matrix σ A (v608917 p)) a (top bot : B → σ) (k : ℕ)
    (N : Fin k → ℤ)
    (u : Fin k → W.M.F) (s : v608917 p), w369767 (fun ω α => Z α ω) → w012146 w →
        Function.Injective (Sum.elim top bot) →
    (∀ β, w004246 (fun j => a (top β, j)) fun j => a (bot β, j)) →
        Function.Injective (fun v => (N v : ZMod p)) →
    (∀ v, IsUnit (s - (N v : v608917 p))) →
    ∑ v, w225675 (ξ Z w a) * (w225675 (ξ Z w a) - dist (u v) (ξ Z (w771942 top bot (N v : v608917 p) w) a)) -
        ∑ β, (v296260 n κ (fun j => a (top β, j)) - v296260 n κ fun j => a (bot β, j)) ≤
      w530770 (v568159 p (fun v => w910115 (N v : ZMod p)) u (w356867 s)) (ξ Z (w771942 top bot s w) a)

def w136085 (ξ : w672285 W n) (κ : ℝ) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → w131897 → ZMod (p ^ n)) (w : Matrix Bool A (v608917 p))
      (j : Fin n)
    (k : ℕ) (N : Fin (k + 2) → ℤ) (c : Fin (k + 2) → ℝ≥0) (s : v608917 p), w369767 (fun ω α => Z α ω) →
        w012146 w →
    Function.Injective (fun v => (N v : ZMod p)) → (∀ v, IsUnit (s - (N v : v608917 p))) → c 0 = 1 →
        c 1 = 1 → (∀ v, c v ≤ 1) →
    dist (v568159 p (fun v => w910115 (N v : ZMod p))
        (fun v => c v • ξ Z (w771942 (fun _ : Unit => false) (fun _ => true) (N v : v608917 p) w)
            (w685963 j))
        (w356867 s))
      ((∑ v, c v) • ξ Z (w771942 (fun _ : Unit => false) (fun _ => true) s w) (w685963 j)) ≤
          √(2 * κ)

def w987148 (ξ : w672285 W n) : Prop :=
  ∀ {A σ I : Type} {τ : I → Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
      [∀ i, Fintype (τ i)] [Finite I]
    (Z : A → w131897 → ZMod (p ^ n)) (w : Matrix σ A (v608917 p)) (L : ∀ i, Matrix (τ i) σ (v608917 p))
    (a : ∀ i, τ i × Fin n → ℝ≥0),
    w369767 (fun ω α => Z α ω) → w012146 w → (∀ i, w012146 (L i)) →
    ∃ E : σ → w131897 → ZMod (p ^ n), w369767 (fun ω α => E α ω) ∧ ∀ ε > 0,
      ∃ (Φ Ψ : W.M.tov747052.Hom W.M.tov747052) (hΦ : w322504.w289513 Φ) (hΨ : w322504.w289513 Ψ),
        (∀ y, w560388.w169362 hΦ (w560388.w169362 hΨ y) = y) ∧
        ∀ i, w623087 (w560388.w169362 hΦ (ξ E (L i) (a i))) (ξ Z (L i * w) (a i)) ε

def w442346 {σ : Type} [DecidableEq σ] (β : σ) (z : v608917 p) : Matrix Unit (σ × Bool) (v608917 p) :=
  Matrix.of fun _ x => if x = (β, false) then 1 else if x = (β, true) then z else 0

def w168363 (ζ : w745122 W n) (ξ : w672285 W n) (κ : ℝ) : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (hj : ∀ β, j β < n)
      (E : σ × Bool → w131897 → ZMod (p ^ n)),
    w369767 (fun ω α => E α ω) → ∃ b : v741353 ζ κ j E, ∀ β (z : v608917 p), ∃ c : ℝ, ∀ᶠ D in atTop,
        ∀ x : v608917 p,
      (WittVector.frobenius)^[D + j β] x = z →
        w623087 (w287216 (w560388.w472139 (n := j β + 1) (fun y => ((b.X β).w284285 y).map (b.w553964 β)) D x) •
            (((b.X β).w284285 0).map (b.w553964 β)).up)
          (ξ E (w442346 β z) (Pi.single ((), ⟨j β, hj β⟩) 1)) (c / (p : ℝ) ^ D)

structure w565755 (ζ : w745122 W n) (ξ : w672285 W n) (κ : ℝ) (l : ℝ≥0) : Prop where
  exact : w560388.v307400 ζ κ
  w515110 : w970193 ζ ξ κ
  mod : w230630 ξ l
  w482450 : w369569 ξ κ
  fibre : w136085 ξ κ
  transport : w987148 ξ
  action : w168363 ζ ξ κ

def w588280 {η : ℝ} {Λ : Finset ℝ} (𝒥 : w080701.w090445 W n η Λ) : Prop :=
  Λ.Nonempty → (∀ l ∈ Λ, w080701.w247121 η l ⊆ w560388.v383305 p) → ∀ lam : ℝ≥0,
      (∀ l ∈ Λ, w080701.v579514 η l ≤ lam) →
    ∃ (ζ : w745122 W n) (ξ : w672285 W n), w216828 ζ (w560388.w262536 η Λ) (w560388.w207313 η Λ) lam ∧
      w565755 ζ ξ (w560388.w262536 η Λ) lam ∧
      ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0),
        w369767 (fun ω α => E α ω) →
        dist (ζ E a) (w158275 𝒥 E a) ^ 2 ≤ n * (∑ q, (a q : ℝ)) ^ 2 *
            ((η * lam) ^ 2 * (Λ.card * w080701.v489123 η))

end w439130.w906888
