import P.M79294

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E (v936915 w931289 w932892 w060389 w395727)
open w439130.E.w816080 (v987712 w628006 v405171)
open w439130.G (w036615 w536022)

structure w328699 {A : v166225} {n : ℕ} (K : v479324 A n) : Prop where
  low : ∀ c y, K.w143539 c y → c ≤ K.Q ^ 200 → K.S.w135607 y
  mid : ∀ c y, K.w143539 c y → c ≤ K.Q ^ 10 → K.w698470 y
  w908526 : ∀ y, K.w698470 y → K.S.w135607 y
  mono : ∀ c c' y, K.w143539 c y → c ≤ c' → K.w143539 c' y
  mv : ∀ (g : w354531) y, A.w152852 y → A.D (g • y) = A.D y ∧ w225675 (g • y).w219048 = w225675 y.w219048 ∧ (∀ c, K.w143539 c y → K.w143539 c (g • y)) ∧
    (K.w493815 y → K.w493815 (g • y)) ∧ (K.w698470 y → K.w698470 (g • y))
  box : ∀ c c' y y', K.w143539 c y → K.w143539 c' y' → c + c' ≤ K.Q ^ 60 → K.w143539 (c + c' + 1) (y ⊞₂ y')
  smul : ∀ (N : ℕ) c y, K.w143539 c y → K.w143539 (N * c) ((N : ℝ≥0) • y)
  w456294 : ∀ y, K.w493815 y → K.w143539 1 ((K.k : ℝ≥0) • y)
  step : ∀ c y (l : ℤ), K.w143539 c y → A.v968609 (y.step l) ∧ -A.v957260 (y.step l) ≤ c * K.D₀
  ind : ∀ (N : ℕ) T x, A.v968609 T → -A.v957260 T ≤ (K.Q : ℝ) ^ 9 * K.D₀ → N ≤ K.ρ → K.w143539 1 x →
    K.w698470 ((N : ℝ≥0) • w560912.v777704 T) ∧ K.w698470 (x ⊞₂ (N : ℝ≥0) • w560912.v777704 T)
  zero : K.w143539 0 0
def w357589 : Prop := ∀ {A : v166225} {n : ℕ} (K : v479324 A n), K.w306008 → w328699 K

structure w545644 {A : v166225} {n : ℕ} (K : v479324 A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
    (Z : 𝒜 → v936915) (w : σ → 𝒜 → A.v129527) : Prop where
  mono : ∀ a y e e' i i' c c', K.w765278 Z w a y e i c → e ≤ e' → i' ≤ i → c ≤ c' → K.w765278 Z w a y e' i' c'
  carry : ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (Z' : 𝒜' → v936915) φ (w' : σ → 𝒜' → A.v129527) (g : w354531) a y e (i i' : ℕ) c,
    (∀ α, Loc (Z α)) → w932892 (w060389 g Z) (v987712 φ Z') (i' * K.π) → w673423 φ w w' → K.w765278 Z w a y e (i + i') c →
    K.w765278 Z' w' a (g • y) e i c
  back : ∀ φ ψ (w' : σ → 𝒜 → A.v129527) (g : w354531) a y e i c, (∀ α, Loc (Z α)) → w932892 (w060389 g Z) (v987712 φ Z) K.π →
    (∀ v, ψ (φ v) = v) → w673423 ψ w w' → K.w765278 Z w a y e (i + 1) c → K.w765278 Z w' a (g⁻¹ • y) e i c
  box : ∀ a b y y' e e' i c c', K.w765278 Z w a y e i c → K.w765278 Z w b y' e' i c' → c + c' ≤ K.Q ^ 60 →
    K.w765278 Z w (a + b) (y ⊞₂ y') (e + e' + 1) i (c + c' + 1)
  smul : ∀ a y e i c (N : ℕ), K.w765278 Z w a y e i c → K.w765278 Z w ((N : ℝ≥0) • a) ((N : ℝ≥0) • y) (N * e) i ((N + 1) * c)
  w456294 : ∀ a y e i, K.w493815 y → K.w765278 Z w a y e i 1 → K.w765278 Z w ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * e) i 1
  zero : ∀ i, (∀ P, w999350 P w) → K.w765278 Z w 0 0 0 i 0
  w381272 : ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → A.v129527) (a : σ × Fin n → ℝ≥0) y e i m, v405171 top bot →
    (∀ β, c β = 0 ∨ ∀ l, w499190 (fun j => a (top β, j)) l ≤ w499190 (fun j => a (bot β, j)) l) →
    (K.w765278 Z (w025540 top bot c w) a y e i m ↔ K.w765278 Z w a y e i m)
  w130928 : ∀ a y e i c, K.w765278 Z w a y e i c → K.S.w836350 Z y e (i * K.π) (c * K.μ)
def w749415 : Prop := ∀ {A : v166225} {n : ℕ} (K : v479324 A n), K.w306008 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (Z : 𝒜 → v936915) (w : σ → 𝒜 → A.v129527), w545644 K Z w
structure w794169 {A : v166225} {n : ℕ} (K : v479324 A n) (σ : Type) [Fintype σ] [DecidableEq σ] [v190655 σ] : Prop where
  frame : ∀ P, w999350 P (K.w581994 σ)
  comp : ∀ {τ : Type} [Fintype τ] [DecidableEq τ] [v190655 τ] (f : τ → σ), Function.Injective f →
    (∀ β, v190655.int (f β) = v190655.int β) → w673423 (fun v => v ∘ Prod.map f id) (K.w581994 τ) (K.w581994 σ ∘ f)
  add : ∀ (α γ : σ) (u : ℤ), α ≠ γ → v190655.int γ = true →
    w673423 (w812860 (w137006 α γ u)) (K.w581994 σ) (w025540 (fun _ : Unit => α) (fun _ => γ) (fun _ => (u : A.v129527)) (K.w581994 σ))
  w381272 : ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → K.C → ℤ), v405171 top bot →
    (∀ v, w759218 top bot (-c) (w759218 top bot c v) = v) ∧ w446596 (w759218 top bot c) ∧
    ((∀ β, v190655.int (top β) = false ∧ v190655.int (bot β) = true) → ∀ e : B → A.v129527,
      w673423 (w759218 top bot c) (w025540 top bot e (K.w581994 σ)) (w025540 top bot (fun β => e β + K.val (c β)) (K.w581994 σ)))
def w695697 : Prop := ∀ {A : v166225} {n : ℕ} (K : v479324 A n), (∀ (σ : Type) [Fintype σ] [DecidableEq σ] [v190655 σ], w794169 K σ) ∧
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (z z' : ι → K.C → ℤ), w346892 K dep 0 = K.w581994 (w536022 dep) ∧
    w093002 K dep 0 = id ∧ (∀ v, w093002 K dep (-z) (w093002 K dep z v) = v) ∧ w673423 (w093002 K dep z) (w346892 K dep z') (w346892 K dep (z' + z)) ∧
    (∀ P, w999350 P (w346892 K dep z)) ∧ w346892 K dep z =
      w025540 (fun β : w036615 dep => ((β, false) : w536022 dep)) (fun β => (β, true)) (fun β => K.val (z (G.w036615.v153197 β))) (K.w581994 (w536022 dep))
def w573220 : Prop := ∀ {A : v166225} {n : ℕ} (K : v479324 A n), K.w306008 → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] [v190655 σ] {τ : Type} [Fintype τ] [DecidableEq τ] [v190655 τ] (f : τ → σ)
  (Z : σ × K.C → v936915) (a : σ × Fin n → ℝ≥0) (b : τ × Fin n → ℝ≥0) (y : A.M.F) (e : ℝ) (i c : ℕ), (∀ α, Loc (Z α)) →
  Function.Injective f → (∀ β, v190655.int (f β) = v190655.int β) → (∀ β j, a (f β, j) = b (β, j)) →
  (∀ x, x.1 ∉ Set.range f → a x = 0) → K.w765278 (Z ∘ Prod.map f id) (K.w581994 τ) b y e i c → K.w765278 Z (K.w581994 σ) a y e i c
def w451254 : Prop := ∀ {A : v166225} {n : ℕ} (K : v479324 A n), K.w306008 → ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (F : w536022 dep × K.C → v936915)
  (z z' : ι → K.C → ℤ) (s t : w036615 dep → ℝ≥0) (ξ : ℝ≥0) (y : A.M.F) (e : ℝ) (i m : ℕ),
  (∀ β, s β ≤ t β ∨ z (G.w036615.v153197 β) = z' (G.w036615.v153197 β)) →
  K.w765278 F (w346892 K dep z) (ξ • G.wt dep s t) y e i m → K.w765278 F (w346892 K dep z') (ξ • G.wt dep s t) y e i m
def w346647 : Prop := ∀ {A : v166225} {n : ℕ} (K : v479324 A n), K.w306008 → (∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 → v936915) (z : 𝒜 → ℝ) (i : ℕ), w931289 Z z 0 →
    (∀ α, K.w922789 ≤ z α) → Fintype.card 𝒜 ≤ K.Q ^ 60 * 2 ^ K.r → 1 ≤ i → K.S.w889322 Z (i * K.π) ∧ K.S.w889322 Z (K.π / 4)) ∧
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ × K.C → v936915) (z : σ → ℝ), w931289 Z (K.v687841 z) 0 → Fintype.card σ ≤ K.Q ^ 15 →
    ((∀ α, K.w922789 ≤ z α) → ∀ i : ℕ, 1 ≤ i → K.S.w889322 Z (i * K.π)) ∧
    (∀ (α γ : σ) (u : ℤ), α ≠ γ → K.w922789 ≤ z γ → |(u : ℝ)| * Real.exp (z γ + K.w922789) ≤ Real.exp (z α) →
      ∃ g : w354531, w932892 (w060389 g Z) (v987712 (w812860 (w137006 α γ u)) Z) (K.π / (K.Q : ℝ) ^ 20)) ∧
    ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → K.C → ℤ), v405171 top bot → (∀ β, K.w922789 ≤ z (bot β)) →
      (∀ β I, |(c β I : ℝ)| * Real.exp (z (bot β) + K.w922789) ≤ Real.exp (z (top β) - K.v187697 I)) →
      ∃ g : w354531, w932892 (w060389 g Z) (v987712 (w759218 top bot c) Z) (K.π / 4)
def w035077 : Prop := ∀ {A : v166225} {n : ℕ} (K : v479324 A n), K.w306008 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (Z : 𝒜 → v936915)
  (w : σ → 𝒜 → A.v129527) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' : ℝ) (i i' c c' : ℕ), K.S.w889322 Z ((10 : ℕ) * K.π) →
  K.w765278 Z w a y e i c → K.w765278 Z w b y' e' i' c' → 10 ≤ i → 10 ≤ i' → c + c' ≤ K.Q ^ 59 → |dist y y' - w113447 K.S a b| ≤ e + e' + 1 ∧
  |w530770 y.w219048 y'.w219048 - w915440 K.S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤ e * w113447 K.S b 0 + e' * (w113447 K.S a 0 + 2 * e) + 1 ∧
  |w225675 y.w219048 - w113447 K.S a 0| ≤ e ∧ |y.v463997| ≤ e ∧ w113447 K.S a a = 0
def w056097 : Prop := ∀ {X : Type} [MetricSpace X] [MulAction w354531 X] [IsIsometricSMul w354531 X] {σ : Type} [Fintype σ] (Z : σ → v936915)
  (pt : X), (∀ α, Loc (Z α)) → w737117 Z pt id 0 0 ∧ (∀ φ p δ p' δ', w737117 Z pt φ p δ → p ≤ p' → δ ≤ δ' → w737117 Z pt φ p' δ') ∧
  (∀ φ φ' p δ p' δ', w737117 Z pt φ p δ → w737117 Z pt φ' p' δ' → w737117 Z pt (φ' ∘ φ) (p + p') (δ + δ')) ∧
  ∀ φ p δ (w189535 : X), w737117 Z pt φ p δ → w737117 Z w189535 φ p (δ + 2 * dist pt w189535)
def w863981 : Prop := ∀ {A : v166225} {n : ℕ} (K : v479324 A n), K.Std → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] [v190655 σ] (Z : σ × K.C → v936915) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0),
  w931289 Z (K.v687841 z) 0 → (∀ α, K.v074912 (v190655.int α) (z α)) → Fintype.card σ ≤ K.Q ^ 15 → ∑ x, (a x : ℝ) ≤ (K.Q : ℝ) ^ 28 →
  ∃ y, K.w493815 y ∧ K.w765278 Z (K.w581994 σ) a y (K.w485201 60) 100 1 ∧ A.D y ≤ K.v818239 z a + K.w485201 60 * K.lam * K.J
def w045280 : Prop := ∀ {A : v166225} {n : ℕ} (K : v479324 A n), K.w306008 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (Z : 𝒜 → v936915)
  (w w' : σ → 𝒜 → A.v129527) (α γ : σ) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (N : Fin K.k → ℤ) (g : Fin K.k → w354531)
  (φ : Fin K.k → (𝒜 → ℤ) → 𝒜 → ℤ), (∀ l, Loc (Z l)) → α ≠ γ → w004246 (fun j => a (α, j)) (fun j => a (γ, j)) →
  Function.Injective N → (∀ v, |N v| ≤ K.k) → K.w493815 y → K.w765278 Z w a y (K.w485201 60) 100 1 → (∀ P, w999350 P w') →
  (∀ v, w932892 (w060389 (g v) Z) (v987712 (φ v) Z) K.π ∧
    w673423 (φ v) w (w025540 (fun _ : Unit => α) (fun _ => γ) (fun _ => (N v : A.v129527)) w')) →
  ∃ C : A.w569116 K.k K.ρ₀ K.k N fun v => g v • y, ∑ v, A.D (g v • y) = K.k * A.D y ∧ ∀ s : A.v129527, w168457 s ≤ 3 * K.J →
    (∀ v, s ≠ N v) → K.w765278 Z (w025540 (fun _ : Unit => α) (fun _ => γ) (fun _ => s) w') ((K.k : ℝ≥0) • a) (C.v892529 s)
      (K.k * (2 * K.w485201 60)) 99 2
def w473098 : Prop := ∀ {A : v166225} {n : ℕ} (K : v479324 A n), K.w306008 → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] [v190655 σ] (Z : σ × K.C → v936915) (z : σ → ℝ) (α γ : σ)
  (a : σ × Fin n → ℝ≥0) (y : A.M.F), w931289 Z (K.v687841 z) 0 → (∀ δ, K.w922789 ≤ z δ) → Fintype.card σ ≤ K.Q ^ 15 → α ≠ γ →
  v190655.int γ = true → z γ + 2 * K.w922789 ≤ z α → K.w493815 y → K.w765278 Z (K.w581994 σ) a y (K.w485201 60) 100 1 →
  w004246 (fun j => a (α, j)) (fun j => a (γ, j)) → K.S.w953472 K.μ fun P => ∀ m : ℕ,
    m * Real.log (P.1 : ℕ) + z γ + K.w922789 ≤ z α → m * Real.log (P.1 : ℕ) ≤ K.J →
    w737117 (X := A.X P.1) Z ((A.v132842 P.1).v885041 ((m : ℝ≥0) • y)) (w812860 (w137006 α γ (((P.1 : ℕ) : ℤ) ^ m))) (K.π / (K.Q : ℝ) ^ 20)
      (m * K.w485201 59)
def w508206 : Prop := ∀ {A : v166225} {n : ℕ} (K : v479324 A n), K.w306008 → ∀ {𝒮 𝒜 σ : Type} [Fintype 𝒮] [DecidableEq 𝒮] [Fintype 𝒜]
  [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (Z₀ : 𝒮 → v936915) (Z : 𝒜 → v936915) (z₀ : 𝒮 → ℝ) (z : 𝒜 → ℝ) (I₀ I : Finset v642603)
  (w : σ → 𝒮 ⊕ 𝒜 → A.v129527) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e : ℝ) (i c : ℕ), w931289 (Sum.elim Z₀ Z) (Sum.elim z₀ z) 0 →
  Disjoint I₀ I → (∀ s, DependsOn (Z₀ s) (I₀ : Set v642603)) → (∀ α, DependsOn (Z α) (I : Set v642603)) →
  (∀ P, w999350 P fun α => w α ∘ Sum.inr) → K.w765278 (Sum.elim Z₀ Z) w a y e i c → 2 * c ≤ K.Q ^ 60 →
  ∃ (h : w354531) (Z' : 𝒜 → v936915) (I' : Finset v642603), w746031 I₀ h ∧ Disjoint I₀ I' ∧
    (∀ α, DependsOn (Sum.elim Z Z' α) (I' : Set v642603)) ∧ (∀ P, w999350 P fun α => w264735 w α ∘ Sum.inr) ∧
    w931289 (Sum.elim Z₀ (Sum.elim Z Z')) (Sum.elim z₀ (Sum.elim z z)) 0 ∧
    K.w765278 (Sum.elim Z₀ (Sum.elim Z Z')) (w264735 w) (w272303 a a) (y ⊞₂ h • y) (2 * e + 1) i (2 * c + 1) ∧
    w113447 K.S (w272303 a a) 0 = √2 * w113447 K.S a 0
def w895936 : Prop := ∀ {A : v166225} {n : ℕ} (K : v479324 A n), K.w306008 → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] [v190655 σ]
  (Z : σ × K.C → v936915) (z : σ → ℝ) (I₀ I : Finset v642603) (a : σ × Fin n → ℝ≥0) (y : A.M.F), w931289 Z (K.v687841 z) 0 →
  Fintype.card σ ≤ K.Q ^ 15 → Disjoint I₀ I → (∀ α c, c ≠ ∅ → DependsOn (Z (α, c)) (I₀ : Set v642603)) →
  (∀ α, DependsOn (Z (α, ∅)) (I : Set v642603)) → K.w765278 Z (K.w581994 σ) a y (K.w485201 60) 100 1 →
  ∃ (U : ℕ → A.M.F) (h : ℕ → w354531), (∀ l, w746031 I₀ (h l)) ∧ U 0 = y ∧ (∀ l, U (l + 1) = U l ⊞₂ h l • U l) ∧
    ∀ l ≤ K.j₀, K.w143539 (K.Q ^ 43) (U l) ∧ w225675 (U l).w219048 ≤ √2 ^ l * w113447 K.S a 0 + 2 ^ l * (2 * K.w485201 60)

def v549297 : Prop := ∀ {A : v166225} (C J δ X Y : ℝ) (q : Nat.Primes) (Λ p : A.X q) (x : A.M.F)
  (T : A.M.Sub Unit) (R k : ℕ), w261602 A C → 1 ≤ R → k ≤ R → A.w152852 x → w904492.w327685 x R → A.v968609 T → (A.v132842 q).w907786 Λ = 0 →
  (A.v132842 q).w907786 p = 0 → 0 ≤ J → 0 ≤ δ → Real.log (q : ℕ) * dist p Λ ≤ J * (w225675 x.w219048 + δ) →
  Real.log (q : ℕ) * (A.v132842 q).b x Λ + J * w530770 x.w219048 x.w219048 - δ * J * w225675 x.w219048 ≤ Real.log (q : ℕ) * (A.v132842 q).b x p →
  -A.w781854 q Λ (x ⊞₂ (k : ℝ≥0) • w560912.v777704 T) ≤ X → A.w781854 q Λ x ≤ Y →
  k * A.w389865 q p T ≤ X + Y + C * R * Real.log (2 * R) +
    J * (k * w530770 (w560912.v777704 T).w219048 x.w219048 + (k : ℝ) ^ 2 / 2 + δ * (2 * w225675 x.w219048 + k))
def w040720 : Prop := ∀ {A : v166225} (C J c w094317 eL eg : ℝ) (q : Nat.Primes) (Λ p : A.X q) (g : w354531)
  (x x' : A.M.F) (S K : A.M.Sub Unit), w261602 A C → A.v968609 S → A.v968609 K → (A.v132842 q).w907786 p = 0 → 0 ≤ J →
  (S ⊔ K) ⊓ x.step c ≤ K → S ≤ x'.step 0 →
  (∀ T, T = S ⊔ K ∨ T = S ⊓ K → A.w389865 q p T ≤ J * w530770 (w560912.v777704 T).w219048 x.w219048 + w094317) →
  (∀ T, A.w389865 q Λ T + J * w530770 (w560912.v777704 T).w219048 x.w219048 - eL ≤ A.w389865 q p T) → Real.log (q : ℕ) * dist (g • p) p ≤ eg →
  A.B.w628717 q S K ≤ J * c * w919496.rel S K - A.w389865 q (g • Λ) S - A.w389865 q Λ K + 4 + 2 * w094317 + 2 * eL + eg +
    J * (dist (g • x) x + 2 * dist x x')

end w439130.w906888.w682013.v992012
