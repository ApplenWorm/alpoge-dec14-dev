import P.M66254
import P.M47110
import P.M43222

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013
open w357961 w357961.w075803 w903466 NumberField v896959 v992012
open w439130.E (v936915 w931289 w932892 w060389 w395727)
open w439130.E.w816080 (v987712)

def v992012.w308158 {σ : Type} {n : ℕ} (o : σ → ℕ) (q : σ × Fin n) : ℝ≥0 := if (q.2 : ℕ) + 1 = o q.1 then 1 else 0

namespace w140411
variable {A : v166225} {n : ℕ} (L : w140411 A n)
structure v502187 : Prop where
  w883062 : 100 ≤ L.U ∧ 0 < n ∧ 10 * n ≤ L.U
  lam : (L.U : ℝ) ^ 30 ≤ L.S.lam ∧ (L.S.lam : ℝ) ^ 2 / 3 ≤ L.S.κ ∧ L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2
  low : L.U ^ 15 * L.ρ ≤ L.S.w392597 ∧ (L.U : ℝ) ^ 16 * L.top ≤ L.S.w806956 ∧ L.S.v159054 ≤ 1 ∧ 2 * L.U ^ 13 < L.S.pmin
  w194281 : (L.U : ℝ) ^ 60 * (L.S.c₀ * (L.S.w392597 : ℝ) ^ 3) ≤ L.J
  w456622 : (L.U : ℝ) ^ 15 * L.S.w456622 ≤ L.μ₁ ∧ 40 * L.S.w392597 * ((L.U : ℝ) ^ 14 * L.top) / L.S.η ≤ L.μ₁ ∧
    (L.U : ℝ) ^ 15 * L.J ^ 2 ≤ L.μ₁ ∧ (L.U : ℝ) ^ 2 * L.μ₁ < L.S.card
  w987722 : 0 < L.π ∧ L.π ≤ 1 / 1000 ∧ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.w794754 - L.x) ≤ L.π ∧ 0 ≤ L.S.w794754 ∧ 1 ≤ L.N ∧
    ∀ p, 0 ≤ p → p ≤ 300 * L.π → L.U * L.N * L.S.w176568 p ≤ L.ε / 10
  size : (L.U : ℝ) ^ 36 * (L.H + L.x) ≤ L.J ∧ w848556 A.F ≤ L.J ∧ 1 ≤ L.H ∧ L.U ≤ L.x
  w771921 : w995773 A L.S.c₀ ∧ w445411 A.F ≤ L.H ∧ (L.U : ℝ) ^ 50 * L.top ≤ L.S.w806956 ∧ L.S.η ≤ 1
  aux : ∃ 𝒬 : Finset Nat.Primes, (∀ q ∈ 𝒬, 2 * L.U ^ 13 < (q : ℕ) ∧ Real.log (q : ℕ) ≤ L.x) ∧ A.dim * L.μ₁ < 𝒬.card
def w630835 : ℝ := (L.S.lam : ℝ) ^ 2 * L.J / L.U
variable {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
def w564828 (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.v129527) (o : σ → ℕ) (D : ℝ) (c : ℕ) : Prop :=
  L.Lift z w (w308158 o) (L.S.κ * D + c * L.w630835) c
structure w111917 (z : 𝒜 → ℝ) (o : σ → ℕ) (D : ℝ) (c : ℕ) : Prop where
  card : Fintype.card 𝒜 + 1 ≤ L.N
  w641148 : ∀ α, L.x ≤ z α
  order : ∀ α, o α ≤ n
  sum : ∑ α, o α + n ≤ L.U
  ht : 4 * |D| ≤ L.U * L.J
  w361913 : c + 10 ≤ L.U
def w891620 {B : Type} [Fintype B] (Z : 𝒜 → v936915) (w : σ → 𝒜 → A.v129527) (top bot : B → σ) (Y : ℝ) (g : ℤ → w354531) : Prop :=
  ∀ N : ℤ, |(N : ℝ)| ≤ Real.exp Y → ∃ φ, w932892 (w060389 (g N) Z) (v987712 φ Z) L.π ∧ w673423 φ w (w025540 top bot (fun _ => N) w)
def w492574 {B : Type} [Fintype B] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.v129527) (top bot : B → σ) (Y : ℝ) : Prop :=
  ∀ Z, w931289 Z z 0 → ∃ g, L.w891620 Z w top bot Y g
def w621266 (z : ℝ) (c : ℕ) : Prop := ∀ j ≤ n, L.w564828 (fun _ : Unit => z) (fun _ _ : Unit => 1) (fun _ => j) (j * z) c
end w140411

namespace v992012
def w561867 {σ B : Type} (top bot : B → σ) (o : σ → ℕ) : Prop :=
  Function.Injective (Sum.elim top bot) ∧ ∀ β, o (bot β) = o (top β) - 1
def w684347 {σ B : Type} [Fintype B] (top : B → σ) (o : σ → ℕ) : ℕ := (Finset.univ.filter fun β => o (top β) ≠ 0).card
def w155615 {R 𝒜 σ : Type} [Mul R] (u : σ → R) (w : σ → 𝒜 → R) : σ → 𝒜 → R := fun α l => u α * w α l
def w582376 {r : ℕ} (z ℓ : ℝ) (I : Finset (Fin r)) : ℝ := z - ℓ * I.card
structure v862333 (F : Type) [Field F] [NumberField F] (n : ℕ) where
  r : ℕ
  card : 2 ^ r ≤ 8 * Module.finrank ℚ F
  mon : Finset (Fin r) → 𝓞 F
  x : ℝ
  one : mon ∅ = 1
  flat : ∀ I, w780992 n (mon I)
  le : (∀ I, w168457 (mon I) ≤ x) ∧ 3 * x ≤ w399445 n F
  w986325 : ∀ (y : 𝓞 F) (z : ℝ), w780992 n y → w168457 y ≤ z → 2 * x ≤ z → ∃ c : Finset (Fin r) → ℤ,
    y = ∑ I, (c I : 𝓞 F) * mon I ∧ (y = 0 → c = 0) ∧ ∀ I, |(c I : ℝ)| ≤ Real.exp (z + w445411 F - x)
def w383170 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), 0 < n → Nonempty (v862333 F n)

def v419745 : Prop := ∀ {A : v166225} {n : ℕ} (L : w140411 A n), L.v502187 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] (Z : 𝒜 → v936915) (Z' : 𝒜' → v936915) (φ : (𝒜 → ℤ) → 𝒜' → ℤ) (w : σ → 𝒜 → A.v129527) (w' : σ → 𝒜' → A.v129527)
  (a : σ × Fin n → ℝ≥0) (y : A.M.F) (g : w354531) (k : ℝ≥0) (D e m : ℝ), 0 < k → A.w152852 y → A.D y ≤ k * D →
  L.S.w710721 Z w (k • a) y (k * e) (90 * L.π) m → L.S.w889322 Z L.π → (∀ α, Loc (Z α)) → w932892 (w060389 g (v987712 φ Z)) Z' L.π →
  w673423 φ w' w → Fintype.card 𝒜' ≤ L.N → ∑ q, (a q : ℝ) ≤ L.U →
  ∃ y', A.v011500 L.ρ D y' ∧ L.S.w710721 Z' w' a y' (e + L.ε / 2) (100 * L.π) m
def w777329 : Prop := ∀ {A : v166225} {n : ℕ} (L : w140411 A n), L.v502187 → (∀ z, L.x ≤ z → L.Base z → ∀ j, L.Lift (fun _ : Unit => z) (fun _ _ : Unit => 1)
    (Pi.single ((), j) 1) 0 1) ∧ ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.v129527),
  ((∀ P, w999350 P w) → L.Lift z w 0 0 0) ∧ ∀ (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ), L.Lift z w a D c →
    (∀ D' c', D + c * L.h ≤ D' + (c' : ℕ) * L.h → c ≤ c' → L.Lift z w a D' c') ∧
    (∀ {τ : Type} [Fintype τ] (f : τ → σ), Function.Injective f → (∀ q, q.1 ∉ Set.range f → a q = 0) →
      L.Lift z (w ∘ f) (fun q => a (f q.1, q.2)) D c) ∧
    ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜 → 𝒜') (z' : 𝒜' → ℝ) (w' : σ → 𝒜' → A.v129527), Function.Injective f →
      z' ∘ f = z → (∀ α v, v489398 w' α v = v489398 w α (v ∘ f)) → L.Lift z' w' a D c
def w700974 : Prop := ∀ {A : v166225} {n : ℕ} (L : w140411 A n), L.v502187 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' σ' : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] (z : 𝒜 → ℝ) (z' : 𝒜' → ℝ) (w : σ → 𝒜 → A.v129527) (w' : σ' → 𝒜' → A.v129527) a a'
  (D D' : ℝ) (c c' : ℕ), 0 ≤ D → 0 ≤ D' → L.v364617 (Sum.elim z z') (w272303 a a') (D + D') (c + c') → L.Lift z w a D c →
  L.Lift z' w' a' D' c' → L.Lift (Sum.elim z z') (w286084 w w') (w272303 a a') (D + D') (c + c' + 1)
def w597945 : Prop := ∀ {A : v166225} {n : ℕ} (L : w140411 A n), L.v502187 → ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (z z' : 𝒜 → ℝ) (w : 𝒜 → A.v129527) (j : Fin n)
  (u : ℕ) (D : ℝ) (c : ℕ), L.v364617 (Sum.elim z z') (w685963 j) D c → (∀ α, z' α + 2 * L.x ≤ z α) → 0 < u →
  Real.log u ≤ L.J → L.Lift (Sum.elim z z') (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0)) (w685963 j) D c →
  L.Lift (Sum.elim z z') (fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => u * w l)) (w685963 j)
    (D + L.κ₁ * Real.log u) (c + 1)
def w485928 : Prop := ∀ {A : v166225} {n : ℕ} (L : w140411 A n), L.v502187 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {σ' : Type} [Fintype σ']
  [DecidableEq σ'] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.v129527) (w' : σ' → 𝒜 → A.v129527) (a : (σ ⊕ σ') × Fin n → ℝ≥0) (k : σ' → 𝒜 → ℤ)
  (D : ℝ) (c : ℕ), L.v364617 z a D c → Fintype.card σ' ≤ L.U → (∀ α β, v489398 w α (k β) = 0) →
  (Matrix.of fun β β' => v489398 w' β (k β')).det ≠ 0 → w370835 (Matrix.of fun β β' => v489398 w' β (k β')).det ≤ L.J ^ 2 →
  (∀ β l, |(k β l : ℝ)| * Real.exp (3 * L.x) ≤ Real.exp (z l)) → L.Lift z (Sum.elim w w') a D c →
  L.Lift z w (fun q => a (.inl q.1, q.2)) D (c + 1)
def w224037 : Prop := ∀ {A : v166225} {n : ℕ} (L : w140411 A n), L.v502187 → ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (z z₁ : 𝒜 → ℝ) (w : 𝒜 → A.v129527)
  (a : Unit × Fin n → ℝ≥0) (u : ℕ) (D : ℝ) (c : ℕ), L.v364617 (Sum.elim z₁ fun α => z α - Real.log u) a D c → 0 < u →
  (∀ α, Real.log u + L.x ≤ z₁ α ∧ z₁ α + L.x ≤ z α) →
  L.Lift (Sum.elim z₁ fun α => z α - Real.log u) (fun _ => Sum.elim w fun l => u * w l) a D c →
  L.Lift z (fun _ => w) a D (c + 1)

structure w734492 {A : v166225} {n : ℕ} (S : v501792 A n) (P : A.w682678) {𝒜 σ B : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    [DecidableEq σ] [Fintype B] (w : σ → 𝒜 → A.v129527) (E : w648824 A n P 𝒜) (top bot : B → σ) (o : σ → ℕ)
    (z : A.v129527 → (A.v163401 P).M.F) : Prop where
  gram : ∀ s, IsUnit (P.2 s) → w530770 (z s) (z 0) = w113447 S (w308158 o) 0 ^ 2 - w684347 top o * S.κ
  w482450 : ∀ (k Q : ℕ) (N : Fin k → ℤ) (u : Fin k → (A.v163401 P).M.F) (s : A.v129527) (t : v608917 P.1), IsUnit (Q : v608917 P.1) →
    Q * t = P.2 s → Function.Injective (fun v => (N v : ZMod P.1)) → (∀ v, IsUnit (t - (N v : v608917 P.1))) →
    ∑ v, w113447 S (w308158 o) 0 * (w113447 S (w308158 o) 0 - dist (u v) (z (N v * Q))) - w684347 top o * S.κ ≤
      w530770 (v568159 P.1 (fun v => w910115 (N v : ZMod P.1)) u (w356867 t)) (z s)
  fibre : ∀ (k Q : ℕ) (N : Fin (k + 2) → ℤ) (c : Fin (k + 2) → ℝ≥0) (s : A.v129527) (t : v608917 P.1), IsUnit (Q : v608917 P.1) →
    Q * t = P.2 s → Function.Injective (fun v => (N v : ZMod P.1)) → (∀ v, IsUnit (t - (N v : v608917 P.1))) → c 0 = 1 →
    c 1 = 1 → (∀ v, c v ≤ 1) → dist (v568159 P.1 (fun v => w910115 (N v : ZMod P.1)) (fun v => c v • z (N v * Q)) (w356867 t))
      ((∑ v, c v) • z s) ≤ √(2 * (w684347 top o * S.κ))
def w369198 : Prop := ∀ {A : v166225} {n : ℕ} (S : v501792 A n) (P : A.w682678) {𝒜 σ B : Type} [Fintype 𝒜] [DecidableEq 𝒜]
  [Fintype σ] [DecidableEq σ] [Fintype B] (w : σ → 𝒜 → A.v129527) (E : w648824 A n P 𝒜) (top bot : B → σ) (o : σ → ℕ), P ∈ S.W →
  w999350 P w → w369767 (fun ω α => E α ω) → w561867 top bot o → (∀ α, o α ≤ n) →
  w734492 S P w E top bot o fun t => S.v749107 (w025540 top bot (fun _ => t) w) (w308158 o) P E
def w566316 : Prop := ∀ {A : v166225} {n : ℕ} (S : v501792 A n) {σ : Type} [Fintype σ] [DecidableEq σ] (o : σ → ℕ),
  (∀ α, o α ≤ n) → w113447 S (w308158 o) 0 ^ 2 = (∑ α, o α : ℕ) * S.κ ∧ ∑ q, (w308158 (n := n) o q : ℝ) ≤ (∑ α, o α : ℕ) ∧
  (∀ α l, w499190 (fun j : Fin n => w308158 o (α, j)) l = if l < o α then 1 else 0) ∧
  (∀ o' : σ → ℕ, (∀ α, o' α ≤ n) → w915440 S (fun q => w308158 o q) (fun q => w308158 o' q) = (∑ α, min (o α) (o' α) : ℕ) * S.κ) ∧
  ∀ {B : Type} [Fintype B] (top bot : B → σ), w561867 top bot o →
    (∀ β, w004246 (fun j : Fin n => w308158 o (top β, j)) fun j => w308158 o (bot β, j)) ∧
    ∑ β, (v296260 n S.κ (fun j => w308158 o (top β, j)) - v296260 n S.κ fun j => w308158 o (bot β, j)) = w684347 top o * S.κ
def w567247 : Prop := ∀ {A : v166225} {n : ℕ} (S : v501792 A n) (P : A.w682678) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
  [DecidableEq σ] (w : σ → 𝒜 → A.v129527) (E : w648824 A n P 𝒜) (o : σ → ℕ) (g : Matrix σ σ A.v129527), P ∈ S.W → w999350 P w →
  w369767 (fun ω α => E α ω) → (∀ α, o α ≤ n) → IsUnit (P.2 g.det) → (∀ α β, g α β ≠ 0 → o α ≤ o β) →
  w999350 P (g * Matrix.of w) ∧ S.v749107 (g * Matrix.of w) (w308158 o) P E = S.v749107 w (w308158 o) P E
def w935808 : Prop := ∀ {A : v166225} {n : ℕ} (S : v501792 A n) (P : A.w682678) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
  [DecidableEq σ] (Z : 𝒜 → v936915) (w : σ → 𝒜 → A.v129527) (o : σ → ℕ) (y : A.M.F) (e p : ℝ), P ∈ S.W → (∀ α, o α ≤ n) →
  (∀ u : σ → A.v129527, (∀ α, IsUnit (P.2 (u α))) →
    (S.w557519 P Z (w155615 u w) (w308158 o) y e p ↔ S.w557519 P Z w (w308158 o) y e p)) ∧
  ∀ (α γ : σ) (N v M : ℤ), α ≠ γ → o γ ≤ o α → N * v = M → IsUnit (M : v608917 P.1) →
    S.w557519 P Z (w025540 (fun _ : Unit => α) (fun _ => γ) (fun _ => N) w) (w308158 o) y e p →
    S.w557519 P Z (w025540 (fun _ : Unit => γ) (fun _ => α) (fun _ => v) (w155615 (Function.update 1 γ M) w))
      (w308158 (o ∘ Equiv.swap α γ)) y e p

def w171898 : Prop := ∀ {A : v166225} {n : ℕ} (L : w140411 A n), L.v502187 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' σ' B : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] [Fintype B] (z : 𝒜 → ℝ) (z' : 𝒜' → ℝ) (w : σ → 𝒜 → A.v129527) (w' : σ' → 𝒜' → A.v129527)
  (top : B → σ) (bot : B → σ') (Y : ℝ), Fintype.card 𝒜 + Fintype.card 𝒜' ≤ L.N →
  (∀ N : ℤ, |(N : ℝ)| ≤ Real.exp Y → ∀ b, ∃ F : 𝒜 → ℤ, (∀ l, |(F l : ℝ)| * Real.exp (z' b + 2 * L.x) ≤ Real.exp (z l)) ∧
    ∀ α, v489398 w α F = ∑ β, if top β = α then N * w' (bot β) b else 0) →
  L.w492574 (Sum.elim z z') (w286084 w w') (Sum.inl ∘ top) (Sum.inr ∘ bot) Y
def w944256 : Prop := ∀ {A : v166225} {n : ℕ} (L : w140411 A n), L.v502187 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B]
  (Z : 𝒜 → v936915) (w : σ → 𝒜 → A.v129527) (o : σ → ℕ) (top bot : B → σ) (y : A.M.F) (g : Fin (L.U ^ 13) → w354531) (c : ℕ)
  (m : ℝ), (∀ α, o α ≤ n) → ∑ α, o α ≤ L.U → w561867 top bot o → A.v011500 L.ρ L.top y → L.S.w953472 m (fun P => w999350 P w ∧
    ∀ v : Fin (L.U ^ 13), L.S.w557519 P Z (w025540 top bot (fun _ => (-((v : ℕ) + 1) : ℤ)) w) (w308158 o) (g v • y) (c * L.ε)
      (95 * L.π)) →
  ∃ C : A.w569116 (L.U ^ 13) L.ρ (L.U ^ 13) (fun v => -((v : ℕ) + 1)) fun v => g v • y, ∀ s : A.v129527, w168457 s ≤ 2 * L.J →
    (∀ v : ℕ, v < L.U ^ 13 → s ≠ (-(v + 1) : ℤ)) → A.v011500 (L.U ^ 13 * L.ρ) ((L.U : ℝ) ^ 45 * L.top) (C.v892529 s) ∧
      L.S.w710721 Z (w025540 top bot (fun _ => s) w) (((L.U ^ 13 : ℕ) : ℝ≥0) • w308158 o) (C.v892529 s)
        ((L.U : ℝ) ^ 13 * (c * L.ε + L.ε / 2)) (95 * L.π) (m + L.μ₁ / 2)
def w826730 : Prop := ∀ {A : v166225} {n : ℕ} (L : w140411 A n), L.v502187 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {B ι : Type} [Fintype B]
  [Fintype ι] (Z : 𝒜 → v936915) (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.v129527) (o : σ → ℕ) (top bot : B → σ) (y y' : A.M.F) (g : ℤ → w354531)
  (t : ι → ℤ) (s : A.v129527) (Y : ℝ) (c : ℕ), w931289 Z z 0 → L.w111917 z o 0 0 → c ≤ L.U → w561867 top bot o →
  A.v011500 L.ρ L.top y →
  L.S.w710721 Z w (w308158 o) y (c * L.ε) (100 * L.π) (c * L.μ₁) → L.w891620 Z w top bot Y g → Y ≤ 2 * L.J →
  Fintype.card ι ≤ L.U ^ 13 → (∀ i, t i ∣ ((L.U ^ 13).factorial : ℤ) ∧ |(t i : ℝ)| * (L.U : ℝ) ^ 13 ≤ Real.exp Y) →
  A.v011500 L.ρ ((L.U : ℝ) ^ 32 * L.top) y' → w225675 y'.w219048 ≤ L.U * L.S.lam → s ≠ 0 → w168457 s ≤ 2 * L.J →
  ∃ q : Nat.Primes, 2 * L.U ^ 13 < (q : ℕ) ∧ Real.log (q : ℕ) ≤ L.x ∧ IsCoprime s ((q : ℕ) : A.v129527) ∧ ∀ m : ℕ, 0 < m →
    (A.v132842 q).b y' ((A.v132842 q).v885041 ((m : ℝ≥0) • y)) ≤ m * (w530770 y.w219048 y'.w219048 + (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3) ∧
    ∀ i, |(t i : ℝ)| * ((q : ℕ) : ℝ) ^ m ≤ Real.exp Y →
      dist ((A.v132842 q).v885041 ((m : ℝ≥0) • y)) ((A.v132842 q).v885041 ((m : ℝ≥0) • g (t i * (q : ℕ) ^ m) • y)) ≤ m * (5 * (L.U * L.ε))
def w042124 : Prop := ∀ {A : v166225} (q : Nat.Primes) {ι : Type} [Fintype ι] (y y' h : A.M.F) (u : ι → A.M.F) (g : ι → w354531)
  (c : ι → ℝ≥0) (m : ℕ) (G r δ a b : ℝ), A.w781854 q ((A.v132842 q).v885041 ((m : ℝ≥0) • y)) h ≤
    ∑ i, A.w781854 q ((A.v132842 q).v885041 ((m : ℝ≥0) • y)) (u i) + G → w225675 y.w219048 = r → (∀ i, dist (u i) (c i • g i • y) ≤ a) →
  (∀ i, dist ((A.v132842 q).v885041 ((m : ℝ≥0) • y)) ((A.v132842 q).v885041 ((m : ℝ≥0) • g i • y)) ≤ m * δ) →
  dist h ((∑ i, c i) • y') ≤ (∑ i, c i : ℝ≥0) * δ → (A.v132842 q).b y' ((A.v132842 q).v885041 ((m : ℝ≥0) • y)) ≤ m * b →
  A.D h ≤ ∑ i, A.D (u i) + G + m * Real.log (q : ℕ) * ((∑ i, c i : ℝ≥0) * (b - r ^ 2 + 2 * δ * r) + Fintype.card ι * a * r)
def w638772 : Prop := ∀ {A : v166225} {n : ℕ} (L : w140411 A n), L.v502187 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B]
  (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.v129527) (o : σ → ℕ) (top bot : B → σ) (s : A.v129527) (Y D : ℝ) (c : ℕ), L.w111917 z o D c → w561867 top bot o →
  L.w492574 z w top bot Y → w168457 s + 2 * L.x ≤ Y → Y ≤ 2 * L.J → (∀ v : ℤ, |v| ≤ L.U ^ 13 → s ≠ v) → L.w564828 z w o D c →
  L.w564828 z (w025540 top bot (fun _ => s) w) o D (c + 1)
def w479627 : Prop := ∀ {A : v166225} {n : ℕ} (L : w140411 A n), L.v502187 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.v129527) (o : σ → ℕ) (α γ : σ) (Y D : ℝ) (c : ℕ), L.w111917 z o D (c - 5) → o γ + 1 = o α →
  L.w492574 z w (fun _ : Unit => α) (fun _ => γ) Y → (L.U : ℝ) ^ 15 * L.x ≤ Y → Y ≤ 2 * L.J → L.w564828 z w o D c →
  L.w564828 z w (o ∘ Equiv.swap α γ) (D - Y) (c + 1)

def w684710 : Prop := ∀ {A : v166225} {n : ℕ} (L : w140411 A n), L.v502187 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (z : 𝒜 → ℝ)
  (w : σ → 𝒜 → A.v129527) (o : σ → ℕ) (D : ℝ) (c : ℕ), ((∀ P, w999350 P w) → L.w564828 z w 0 0 0) ∧ (L.w564828 z w o D c →
    (∀ D' c', D ≤ D' → c ≤ c' → L.w564828 z w o D' c') ∧ L.w564828 z w o (D - (L.U : ℝ) ^ 30 * L.x) (c + 1) ∧
    (∀ g : Matrix σ σ A.v129527, (∀ α, o α ≤ n) → g.det ≠ 0 → w370835 g.det ≤ L.J → (∀ α β, g α β ≠ 0 → o α ≤ o β) →
      (∀ α, L.x ≤ z α) → Fintype.card 𝒜 ≤ L.N → L.w564828 z (g * Matrix.of w) o D (c + 1)) ∧
    (∀ {τ : Type} [Fintype τ] [DecidableEq τ] (f : τ → σ), Function.Injective f → (∀ α, α ∉ Set.range f → o α = 0) →
      L.w564828 z (w ∘ f) (o ∘ f) D c) ∧
    (∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜' → 𝒜) (w' : σ → 𝒜' → A.v129527), Function.Injective f →
      (∀ α v, v489398 w α v = v489398 w' α (v ∘ f)) → (∀ α, L.x ≤ z α) → Fintype.card 𝒜 ≤ L.N → (∀ α, o α ≤ n) →
      ∑ α, o α ≤ L.U → L.w564828 (z ∘ f) w' o D (c + 1)) ∧
    ∀ {𝒜' σ' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] (z' : 𝒜' → ℝ) (w' : σ' → 𝒜' → A.v129527) o' D' c',
      L.v364617 (Sum.elim z z') (w308158 (Sum.elim o o')) (L.S.κ * (D + D') + (c + c' + 1 : ℕ) * L.w630835) (c + c') →
      L.w564828 z' w' o' D' c' → L.w564828 (Sum.elim z z') (w286084 w w') (Sum.elim o o') (D + D') (c + c' + 2))
def w490509 : Prop := ∀ {A : v166225} {n : ℕ} (L : w140411 A n), L.v502187 → L.Base (3 * L.x) → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.v129527) (o : σ → ℕ) (α : σ) (δ : A.v129527) (Y D : ℝ) (c : ℕ), L.w111917 z o D c → Fintype.card 𝒜 + 2 ≤ L.N →
  ∑ β, o β + 2 * n ≤ L.U → o α ≠ 0 → δ ≠ 0 → w168457 δ ≤ L.J → (L.U : ℝ) ^ 15 * L.x ≤ Y → Y ≤ 2 * L.J →
  (∀ N : ℤ, |(N : ℝ)| ≤ Real.exp Y → ∃ F : 𝒜 → ℤ, (∀ l, |(F l : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (z l)) ∧
    ∀ β, v489398 w β F = if α = β then N * δ else 0) →
  L.w564828 z w o D c → L.w564828 z w (Function.update o α (o α - 1)) (D - Y) (c + 7)
def w783373 : Prop := ∀ {A : v166225} {n : ℕ} (L : w140411 A n), L.v502187 → ∀ (z : ℝ) (j : Fin n) (c c' : ℕ), 2 ≤ L.N → 10 * L.x ≤ z → z ≤ 2 * L.J →
  c + c' + 5 ≤ L.U → L.Lift (fun _ : Unit => z / 2 + 3 * L.x) (fun _ _ : Unit => 1) (Pi.single ((), j) 1)
    (((j : ℕ) + 1) * L.κ₁ * (z / 2 + 3 * L.x)) c →
  (∀ i : Fin n, (i : ℕ) + 1 = j → L.Lift (fun _ : Unit => z - Real.log (w140411.v490912 z)) (fun _ _ : Unit => 1)
    (Pi.single ((), i) 1) (((i : ℕ) + 1) * L.κ₁ * (z - Real.log (w140411.v490912 z))) c') →
  L.Lift (fun _ : Unit => z) (fun _ _ : Unit => 1) (Pi.single ((), j) 1) (((j : ℕ) + 1) * L.κ₁ * z) (c + c' + 5)
def w850008 : Prop := ∀ {A : v166225} {n : ℕ} (L : w140411 A n), L.v502187 → ∀ (p : ℕ) (z : ℝ), 2 ≤ L.N → 6 * n * (p + 1) ^ n ≤ L.U → 2 ^ p * (10 * L.x) ≤ z →
  z ≤ 2 * L.J → (∀ z' ∈ w140411.w926195 L.x p z, L.Base z') → L.w621266 z (6 * n * (p + 1) ^ n)

structure w077896 {A : v166225} {n : ℕ} (L : w140411 A n) {H T : ℝ} (G : w535074 A.F n (L.U ^ 13) H T) (c₀ : ℕ) : Prop where
  size : 4 * H ≤ L.J ∧ 0 ≤ T ∧ 8 * T ≤ L.J
  count : 2 * 2 ^ G.r + 2 ≤ L.N ∧ 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n ≤ L.U
  base : L.Base (3 * L.x) ∧ ∀ i ≤ G.r, L.w621266 (L.J - (G.ℓ + 4 * L.x) * i) c₀
def w586649 : Prop := ∀ {A : v166225} {n : ℕ} (L : w140411 A n), L.v502187 → ∀ {H T : ℝ} (G : w535074 A.F n (L.U ^ 13) H T) (c₀ : ℕ), w077896 L G c₀ →
  ∀ (S : Finset (Fin G.r)) (i j : ℕ), i + S.card ≤ G.r → j ≤ n →
  L.w564828 (fun I : {I // I ⊆ S} => w582376 (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I.1)
    (fun I I' : {I // I ⊆ S} => w733528 G.s I.1 I'.1) (fun I => j - I.1.card)
    (∑ I : {I // I ⊆ S}, (j - I.1.card : ℕ) * w582376 (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I.1)
    ((c₀ + 3) * (S.card + 1) ^ j - 3)
section Flag
variable {F : Type} [Field F] [NumberField F] {r m : ℕ} {s : Fin r → 𝓞 F} {ℓ H T : ℝ} (Φ : w579768 s m ℓ H T)
abbrev w399436 : Type := {I : w489830 m r // Φ.cut ≤ Φ.rank I}
def w396685 (I : w399436 Φ) (J : Finset (Fin r)) : 𝓞 F := ∑ I', Φ.g I.1 I' * w733528 s I'.1 J
def w667055 (I : w399436 Φ) : ℕ := m - I.1.1.card
def w391368 (z : Finset (Fin r) → ℝ) : ℝ := ∑ I : w399436 Φ, (w667055 Φ I : ℝ) * z I.1.1
end Flag
def w788221 : Prop := ∀ {A : v166225} {n : ℕ} (L : w140411 A n), L.v502187 → ∀ {H T : ℝ} (G : w535074 A.F n (L.U ^ 13) H T) (c₀ : ℕ), w077896 L G c₀ →
  ∀ (j : ℕ) (hj : j < n), L.w564828 (w582376 L.J (G.ℓ + 4 * L.x))
    (Sum.elim (fun _ : Unit => w733528 G.s ∅) (w396685 (G.flag j hj))) (Sum.elim (fun _ => j + 1) (w667055 (G.flag j hj)))
    ((j + 1) * L.J + w391368 (G.flag j hj) (w582376 L.J (G.ℓ + 4 * L.x))) (12 * n * (c₀ + 1) * (G.r + 1) ^ n)
def w532143 : Prop := ∀ {A : v166225} {n : ℕ} (L : w140411 A n), L.v502187 → ∀ {H T : ℝ} (G : w535074 A.F n (L.U ^ 13) H T) (c₀ : ℕ), w077896 L G c₀ →
  ∀ (j : ℕ) (hj : j < n) {C : Type} [Fintype C] [DecidableEq C] (ω : C → A.v129527) (z : C → ℝ) (o c : ℕ) (D : ℝ),
  2 ^ G.r + Fintype.card C + 2 ≤ L.N → (∀ b, L.x ≤ z b) → o ≤ n → |D| ≤ n * L.J → c ≤ 40 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n →
  L.w564828 (Sum.elim (w582376 L.J (G.ℓ + 4 * L.x)) z) (w286084 (w396685 (G.flag j hj)) fun _ : Unit => ω)
    (Sum.elim (w667055 (G.flag j hj)) fun _ => o) (D + w391368 (G.flag j hj) (w582376 L.J (G.ℓ + 4 * L.x))) c →
  L.w564828 z (fun _ : Unit => ω) (fun _ => o) D (c + 10 * n * (G.r + 1) ^ n)
def w287427 : Prop := ∀ {A : v166225} {n : ℕ} (L : w140411 A n), L.v502187 → ∀ {H T : ℝ} (G : w535074 A.F n (L.U ^ 13) H T) (c₀ : ℕ), w077896 L G c₀ →
  ∀ {C : Type} [Fintype C] [DecidableEq C] (ω : C → A.v129527) (z : C → ℝ) (z₀ : ℝ), (∃ b, ω b = 1) → (∀ b, w780992 n (ω b)) →
  (∀ b, L.x ≤ z b ∧ z b + w168457 (ω b) ≤ z₀) → 2 ^ G.r + Fintype.card C + 2 ≤ L.N → 4 * z₀ ≤ L.J → ∀ j ≤ n,
  L.w564828 z (fun _ : Unit => ω) (fun _ => j) (j * (z₀ + T)) (j * (35 * n * (c₀ + 1) * (G.r + 1) ^ n))

end v992012
end w439130.w906888.w682013
