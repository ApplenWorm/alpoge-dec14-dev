import P.M89267

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w816080
open w357961 w357961.w075803 w903466 w439130.E.v208099 w439130.E.v307400
open w439130.G (w036615 w536022)

def w614892 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), v930451 S b C J t Q →
  4000 ≤ t ∧ t ^ 20 ≤ (S.lam : ℝ) ∧ (S.lam : ℝ) * t ^ 29 ≤ J ^ (1 / 10 : ℝ) ∧ t ^ (b + 30) ≤ J ^ (1 / 10 : ℝ) ∧
    Real.exp (-t) ≤ J⁻¹
def w514786 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), v930451 S b C J t Q → (w997149 S b J t Q).w306008
def w199026 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), v930451 S b C J t Q → (w997149 S b J t Q).w863981
def w184503 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), v930451 S b C J t Q → (w997149 S b J t Q).w132816
def w226893 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), v930451 S b C J t Q → (w997149 S b J t Q).w755092

structure w328699 {A : v746865} {d : v622112 A} {n : ℕ} (K : v479324 d n) : Prop where
  low : ∀ c y, K.w143539 c y → c ≤ K.Q ^ 60 → K.S.w135607 y
  mid : ∀ c y, K.w143539 c y → c ≤ K.Q ^ 10 → K.w698470 y
  w908526 : ∀ y, K.w698470 y → K.S.w135607 y
  mono : ∀ c c' y, K.w143539 c y → c ≤ c' → K.w143539 c' y
  mv : ∀ (g : w354531) y, A.w152852 y → d.D (g • y) = d.D y ∧ w225675 (g • y).w219048 = w225675 y.w219048 ∧ (∀ c, K.w143539 c y → K.w143539 c (g • y)) ∧
    (K.w493815 y → K.w493815 (g • y)) ∧ (K.w698470 y → K.w698470 (g • y))
  box : ∀ c c' y y', K.w143539 c y → K.w143539 c' y' → c + c' ≤ K.Q ^ 60 → K.w143539 (c + c' + 1) (y ⊞₂ y')
  smul : ∀ (N : ℕ) c y, K.w143539 c y → K.w143539 (N * c) ((N : ℝ≥0) • y)
  w456294 : ∀ y, A.w152852 y → K.w493815 y → K.w143539 1 ((K.k : ℝ≥0) • y)
  step : ∀ c y (l : ℤ), K.w143539 c y → A.v968609 (y.step l) ∧ -d.deg (y.step l) ≤ c * K.D₀
  ind : ∀ (N : ℕ) T x, A.v968609 T → -d.deg T ≤ (K.Q : ℝ) ^ 9 * K.D₀ → N ≤ K.ρ → K.w143539 1 x →
    K.w698470 ((N : ℝ≥0) • w560912.v777704 T) ∧ K.w698470 (x ⊞₂ (N : ℝ≥0) • w560912.v777704 T)
  zero : K.w143539 0 0
def w357589 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (K : v479324 d n), K.w306008 → w328699 K

structure w545644 {A : v746865} {d : v622112 A} {n : ℕ} (K : v479324 d n) (σ : Type) [Fintype σ] [DecidableEq σ] : Prop where
  mono : ∀ (Z : σ → v936915) a y e e' i i' c c', K.w765278 Z a y e i c → e ≤ e' → i' ≤ i → c ≤ c' → K.w765278 Z a y e' i' c'
  mv : ∀ (Z : σ → v936915) a y e i c (g : w354531), (∀ α, Loc (Z α)) → K.w765278 Z a y e i c → K.w765278 (w060389 g Z) a (g • y) e i c
  off : ∀ (Z Z' : σ → v936915) a y e i c, w932892 Z Z' K.π → K.w765278 Z a y e (i + 1) c → K.w765278 Z' a y e i c
  box : ∀ (Z : σ → v936915) a b y y' e e' i c c', K.w765278 Z a y e i c → K.w765278 Z b y' e' i c' → c + c' ≤ K.Q ^ 60 →
    K.w765278 Z (a + b) (y ⊞₂ y') (e + e' + 1) i (c + c' + 1)
  smul : ∀ (Z : σ → v936915) a y e i c (N : ℕ), K.w765278 Z a y e i c → K.w765278 Z ((N : ℝ≥0) • a) ((N : ℝ≥0) • y) (N * e) i ((N + 1) * c)
  w456294 : ∀ (Z : σ → v936915) a y e i, K.w493815 y → K.w765278 Z a y e i 1 → K.w765278 Z ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * e) i 1
  zero : ∀ (Z : σ → v936915) i, K.w765278 Z 0 0 0 i 0
  ext : ∀ {τ : Type} [Fintype τ] [DecidableEq τ] (f : τ → σ) (Z : σ → v936915) (a : σ × Fin n → ℝ≥0) b y e i c,
    Function.Injective f → (∀ β j, a (f β, j) = b (β, j)) → (∀ x, x.1 ∉ Set.range f → a x = 0) →
    K.w765278 (Z ∘ f) b y e i c → K.w765278 Z a y e i c
  w130928 : ∀ (Z : σ → v936915) a y e i c, K.w765278 Z a y e i c → v234420.w836350 K.S Z y e (i * K.π) (c * K.μ)
def w749415 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (K : v479324 d n), K.w306008 → ∀ (σ : Type) [Fintype σ] [DecidableEq σ], w545644 K σ

def w447936 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (K : v479324 d n), K.w306008 → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z Z' : σ → v936915) (z : σ → ℝ) (g : w354531),
  w931289 Z z 0 → (∀ α, K.w922789 ≤ z α) → Fintype.card σ ≤ K.Q ^ 15 →
  w889322 K.S Z K.π 0 ∧ w889322 K.S Z (10 * K.π) 0 ∧ (w932892 (w060389 g Z) Z' K.π → w889322 K.S Z' (10 * K.π) 0)
def w035077 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (K : v479324 d n), K.w306008 → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → v936915) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' : ℝ)
  (i i' c c' : ℕ), w889322 K.S Z (10 * K.π) 0 → K.w765278 Z a y e i c → K.w765278 Z b y' e' i' c' → 10 ≤ i → 10 ≤ i' → c + c' ≤ K.Q ^ 59 →
  |dist y y' - w113447 K.S a b| ≤ e + e' + 1 ∧
  |w530770 y.w219048 y'.w219048 - w915440 K.S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤ e * w113447 K.S b 0 + e' * (w113447 K.S a 0 + 2 * e) + 1 ∧
  |w225675 y.w219048 - w113447 K.S a 0| ≤ e ∧ |y.v463997| ≤ e ∧ w113447 K.S a a = 0

def w511673 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (K : v479324 d n), K.w306008 → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B] (top bot : B → σ) (c : B → ℤ)
  (Z : σ → v936915) (z : σ → ℝ), v405171 top bot → Fintype.card B ≤ K.Q → w931289 Z z 0 →
  (∀ β, |(c β : ℝ)| * Real.exp (z (bot β) + K.w922789) ≤ Real.exp (z (top β))) →
  ∃ g : w354531, w932892 (w060389 g Z) (v987712 (w628006 top bot c) Z) (K.π / 4)
def w584462 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (K : v479324 d n) {σ : Type} [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B] (top bot : B → σ)
  (c : B → ℤ) (Z : σ → v936915) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e : ℝ) (i m : ℕ), v405171 top bot →
  (∀ β, c β = 0 ∨ ∀ l, w499190 (fun j => a (top β, j)) l ≤ w499190 (fun j => a (bot β, j)) l) →
  (K.w765278 (v987712 (w628006 top bot c) Z) a y e i m ↔ K.w765278 Z a y e i m)
def w451254 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (K : v479324 d n) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (F : w536022 dep → v936915)
  (z : ι → ℤ) (s t : w036615 dep → ℝ≥0) (ξ : ℝ≥0) (y : A.M.F) (e : ℝ) (i m : ℕ), (∀ β, s β ≤ t β ∨ z (G.w036615.v153197 β) = 0) →
  (K.w765278 (G.v099498 dep z F) (ξ • G.wt dep s t) y e i m ↔ K.w765278 F (ξ • G.wt dep s t) y e i m)
def w056097 : Prop := ∀ {A : v746865} {q : Nat.Primes} {σ : Type} [Fintype σ] (Z : σ → v936915) (pt : A.X q), (∀ α, Loc (Z α)) →
  w737117 Z pt id 0 0 ∧ (∀ φ p δ p' δ', w737117 Z pt φ p δ → p ≤ p' → δ ≤ δ' → w737117 Z pt φ p' δ') ∧
  (∀ φ φ' p δ p' δ', w737117 Z pt φ p δ → w737117 Z pt φ' p' δ' → w737117 Z pt (φ' ∘ φ) (p + p') (δ + δ')) ∧
  ∀ φ p δ (w189535 : A.X q), w737117 Z pt φ p δ → w737117 Z w189535 φ p (δ + 2 * dist pt w189535)
def w473098 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (K : v479324 d n), K.Std → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → v936915) (z : σ → ℝ) (α γ : σ) (a : σ × Fin n → ℝ≥0) (y : A.M.F),
  K.w895110 Z z α γ a y → K.S.w953472 K.μ fun q => ∀ m : ℕ, m * Real.log (q : ℕ) + z γ + K.w922789 ≤ z α →
    m * Real.log (q : ℕ) ≤ K.J → w737117 (A := A) (q := q) Z ((A.pl q).v885041 ((m : ℝ≥0) • y))
      (fun v => Function.update v α (v α + ((q : ℕ) : ℤ) ^ m * v γ)) (K.π / (K.Q : ℝ) ^ 20) (m * K.w485201 59)

def v549297 : Prop := ∀ {A : v746865} (d : v622112 A) (C J δ X Y : ℝ) (q : Nat.Primes) (Λ p : A.X q) (x : A.M.F)
  (T : A.M.Sub Unit) (R k : ℕ), d.w292158 C → 1 ≤ R → k ≤ R → A.w152852 x → w904492.w327685 x R → A.v968609 T → (A.pl q).w907786 Λ = 0 →
  (A.pl q).w907786 p = 0 → 0 ≤ J → 0 ≤ δ → Real.log (q : ℕ) * dist p Λ ≤ J * (w225675 x.w219048 + δ) →
  Real.log (q : ℕ) * (A.pl q).b x Λ + J * w530770 x.w219048 x.w219048 - δ * J * w225675 x.w219048 ≤ Real.log (q : ℕ) * (A.pl q).b x p →
  -w781854 d q Λ (x ⊞₂ (k : ℝ≥0) • w560912.v777704 T) ≤ X → w781854 d q Λ x ≤ Y →
  k * w389865 d q p T ≤ X + Y + C * R * Real.log (2 * R) +
    J * (k * w530770 (w560912.v777704 T).w219048 x.w219048 + (k : ℝ) ^ 2 / 2 + δ * (2 * w225675 x.w219048 + k))
def w040720 : Prop := ∀ {A : v746865} (d : v622112 A) (J c w094317 eL eg : ℝ) (q : Nat.Primes) (Λ p : A.X q) (g : w354531)
  (x x' : A.M.F) (S K : A.M.Sub Unit), A.v968609 S → A.v968609 K → (A.pl q).w907786 p = 0 → 0 ≤ J →
  (S ⊔ K) ⊓ x.step c ≤ K → S ≤ x'.step 0 →
  (∀ T, T = S ⊔ K ∨ T = S ⊓ K → w389865 d q p T ≤ J * w530770 (w560912.v777704 T).w219048 x.w219048 + w094317) →
  (∀ T, w389865 d q Λ T + J * w530770 (w560912.v777704 T).w219048 x.w219048 - eL ≤ w389865 d q p T) → Real.log (q : ℕ) * dist (g • p) p ≤ eg →
  w628717 A q S K ≤ J * c * w919496.rel S K - w389865 d q (g • Λ) S - w389865 d q Λ K + 4 + 2 * w094317 + 2 * eL + eg +
    J * (dist (g • x) x + 2 * dist x x')

end w439130.E.w816080
