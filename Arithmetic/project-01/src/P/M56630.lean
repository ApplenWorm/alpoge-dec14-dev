import P.M82468

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.v902892
open w357961 w357961.w075803 w903466 w439130.E.v208099

def w379816 : Prop :=
  ∀ {A : v746865} {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → v936915) (z : σ → ℝ) (α γ : σ) (y : A.M.F) (ρ k H : ℕ)
    (N : Fin k → ℤ) (π : ℝ),
    w931289 Z z π → α ≠ γ → Function.Injective N → (∀ v, |N v| ≤ H) → 1 ≤ H → A.w152852 y → w904492.w327685 y ρ →
    Nonempty (w194980 Z α γ y ρ k N H (2 * π + 2 * H * Real.exp (z γ - z α)))

def w860172 : Prop :=
  ∀ {A : v746865} {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → v936915) (α γ : σ) (y : A.M.F) (ρ k H : ℕ)
    (N : Fin k → ℤ) (π' : ℝ),
    (∀ δ, Loc (Z δ)) → 0 ≤ π' → (∀ v, w514042 (v008408 Z) (v008408 (w519805 Z α γ 1 (N v))) ≤ π') → Function.Injective N →
    (∀ v, |N v| ≤ H) → 1 ≤ H → A.w152852 y → w904492.w327685 y ρ → Nonempty (w194980 Z α γ y ρ k N H π')

def w283219 : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → v936915) (α γ : σ) (I I' : Finset v642603) (x c π : ℝ) (χ : ℤ),
    α ≠ γ → w153885 (fun _ : Unit => Z α) (fun _ => x) I' → Disjoint I I' → (∀ δ, δ ≠ α → DependsOn (Z δ) (I : Set v642603)) →
    v780494 (fun ω => Real.exp c < |(Z γ ω : ℝ)|) ≤ π → w514042 (v008408 Z) (v008408 (w519805 Z α γ 1 χ)) ≤ π + 2 * |(χ : ℝ)| * Real.exp (c - x)

def w780269 : Prop :=
  ∀ {A : v746865} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → v936915} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : w194980 Z α γ y ρ k N H π') (s : ℤ × ℤ), F.v364617 s → F.E.w932892 (v385319 s)

def w134188 : Prop :=
  ∀ {A : v746865} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → v936915} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : w194980 Z α γ y ρ k N H π') {d : v622112 A} {n : ℕ} (S : w143928 d n) (s : ℤ × ℤ),
    A.w152852 y → F.v364617 s → A.w152852 (F.v892529 s) ∧ w904492.w327685 (F.v892529 s) (k * ρ) ∧ (F.v892529 s).v463997 = k * y.v463997 ∧
      d.D (F.v892529 s) ≤ F.v764731 S + (k * ρ : ℝ) ^ 2 * ht s

def w651097 : Prop :=
  ∀ {A : v746865} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → v936915} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : w194980 Z α γ y ρ k N H π') (s s' : ℤ × ℤ), F.v364617 s → F.v364617 s' → w225675 (F.v892529 s).w219048 = w225675 (F.v892529 s').w219048

def w236067 : Prop :=
  ∀ {A : v746865} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → v936915} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : w194980 Z α γ y ρ k N H π') {d : v622112 A} {n : ℕ} (S : w143928 d n) (s : ℤ × ℤ) (a : σ × Fin n → ℝ≥0) (e p m T : ℝ),
    0 < n → α ≠ γ → (∀ δ, Loc (Z δ)) → A.w152852 y → w710721 S Z a y e p m →
    w004246 (fun j => a (α, j)) (fun j => a (γ, j)) → 0 < k → 2 * k + 8 ≤ S.pmin ∧ 2 * H < S.pmin → F.v364617 s →
    ht s + Real.log (H + 1) ≤ T →
    let δ := k * e + √(4 * (k * ρ) * S.η)
    let μ := v296260 n S.κ (fun j => a (α, j)) - v296260 n S.κ (fun j => a (γ, j)) + S.w553183 k (∑ x, (a x : ℝ))
    let m' := m + 4 * (k * ρ) * F.v764731 S / S.η + 2 * (k + 1) * T
    w710721 S (w519805 Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.v892529 s) (δ / k + √(2 * μ / k)) (p - π') m' ∧
      ∀ m'', w889322 S Z (p - π') m'' → m' + m'' < S.W.card →
        k * w113447 S a 0 ^ 2 - μ - δ * w113447 S a 0 ≤ w225675 (F.v892529 s).w219048 * w113447 S a 0 ∧ w225675 (F.v892529 s).w219048 ≤ k * w113447 S a 0 + δ

def w745676 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w080701.w630197 p) (n : ℕ) (ζ : w745122 W n) (κ κ₁ : ℝ) (l : ℝ≥0)
    {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ) (e e₀ b : ℝ)
    (E : σ → w131897 → ZMod (p ^ n)) (N : Fin k → ℤ) (s₁ s₂ : ℤ) (u : Fin k → W.M.F) (x : W.M.F),
    w216828 ζ κ κ₁ l → w151421 ζ κ α γ a k e → 0 < n → α ≠ γ → 0 < k → w369767 (fun ω α => E α ω) →
    Function.Injective (fun v => (N v : ZMod p)) → ¬ (p : ℤ) ∣ s₂ →
    (∀ v, dist (u v) (ζ (Function.update E α fun ω => E α ω + (N v : ZMod (p ^ n)) * E γ ω) a) ≤ e₀) →
    dist x (v568159 (K := AlgebraicClosure (ZMod p)) p (fun v => w910115 (N v : ZMod p)) u (w910115 ((s₁ : ZMod p) / s₂))) ≤ b →
    let w056248 := Function.update E α fun ω => (s₂ : ZMod (p ^ n)) * E α ω + (s₁ : ZMod (p ^ n)) * E γ ω
    let r := w225675 (ζ E a)
    let δ := k * e₀ + b
    let μ := v296260 n κ (fun j => a (α, j)) - v296260 n κ (fun j => a (γ, j)) + e
    k * r ^ 2 - μ - δ * r ≤ w530770 x (ζ w056248 a) ∧ dist ((k : ℝ≥0)⁻¹ • x) (ζ w056248 a) ≤ δ / k + √(2 * μ / k) ∧
      w225675 x ≤ k * r + δ

def w420663 : Prop :=
  ∀ {A : v746865} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → v936915} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : w194980 Z α γ y ρ k N H π') {d : v622112 A} {n : ℕ} (S : w143928 d n) (s : ℤ × ℤ) (T : ℝ),
    F.v364617 s → 2 * H < S.pmin → ht s + Real.log (H + 1) ≤ T →
    S.w953472 (4 * (k * ρ) * F.v764731 S / S.η + 2 * (k + 1) * T) fun P =>
      ¬ ((P : ℕ) : ℤ) ∣ s.2 ∧ Function.Injective (fun v => (N v : ZMod P)) ∧
      (∀ v, ((s.1 - N v * s.2 : ℤ) : ZMod P) ≠ 0) ∧
      dist (A.w420401 P (F.v892529 s)) (v568159 (K := AlgebraicClosure (ZMod P)) P (fun v => w910115 (N v : ZMod P))
        (fun v => A.w420401 P (F.E.z v)) (w910115 ((s.1 : ZMod P) / s.2))) ≤ √(4 * (k * ρ) * S.η)

def w415856 : Prop :=
  ∀ {A : v746865} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → v936915} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : w194980 Z α γ y ρ k N H π') {d : v622112 A} {n : ℕ} (S : w143928 d n),
    A.w152852 y → 2 ≤ k → (∀ v, N v < 0) → ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
      (∀ t : Finset Nat.Primes, ∑ ℓ ∈ t, τ₀ ℓ * Real.log (ℓ : ℕ) ≤ F.v764731 S) ∧
      ∀ (ℓ : Nat.Primes) (u : ℕ), 0 < u →
        let m : ℝ≥0 := padicValInt ℓ u
        dist ((A.pl ℓ).v885041 (m • (k : ℝ≥0)⁻¹ • F.v892529 (0, 1))) ((A.pl ℓ).v885041 (m • (k : ℝ≥0)⁻¹ • F.v892529 ((u : ℤ), 1))) ≤
          2 * m + √(m ^ 2 * (8 * (w225675 (F.v892529 (0, 1)).w219048 / k) + 4) + 4 * m * (ρ + 1) * τ₀ ℓ / k)

def w938508 : Prop :=
  ∀ (n : ℕ) (κ : ℝ) (a a' : Fin n → ℝ≥0), 0 ≤ κ → w004246 a a' →
    0 ≤ v296260 n κ a - v296260 n κ a' ∧ v296260 n κ a - v296260 n κ a' ≤ n * κ

def w592067 : Prop := w745676 ∧ w420663 ∧ w860172 ∧ w283219 ∧ w379816 ∧ w780269 ∧ w134188 ∧ w651097 ∧ w236067 ∧ w415856 ∧ w938508

def w332632 : Prop :=
  ∀ {A : v746865} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → v936915} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : w194980 Z α γ y ρ k N H π') {d : v622112 A} {n : ℕ} (S : w143928 d n) (b C : ℕ) (J t : ℝ) (a : σ × Fin n → ℝ≥0) (e p m : ℝ) (s : ℤ × ℤ),
    v037641 S b J t → w524132 n b C S.c₀ J t → 0 < n → α ≠ γ → (∀ δ, Loc (Z δ)) → A.w152852 y → w710721 S Z a y e p m →
    ∑ x, (a x : ℝ) ≤ t ^ 3 → w004246 (fun j => a (α, j)) (fun j => a (γ, j)) →
    0 < k ∧ (k : ℝ) ≤ t ^ 9 → (H : ℝ) ≤ t ^ 10 → (ρ : ℝ) ≤ t ^ (b + 16) →
    d.D y ≤ J ^ (5 / 4 : ℝ) → F.v364617 s → ht s ≤ J ^ (3 / 2 : ℝ) →
    F.v764731 S ≤ J ^ (3 / 2 : ℝ) ∧ d.D (F.v892529 s) ≤ J ^ 2 ∧ ((k * ρ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) ∧
      w710721 S (w519805 Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.v892529 s) (e + 1 + S.lam * √(n / k)) (p - π') (m + J ^ 5)

def w767159 : Prop := w745676 ∧ w420663 ∧ w379816 ∧ w780269 ∧ w134188 ∧ w651097 ∧ w236067 ∧ w415856 ∧ w938508

def w514092 : Prop := w332632

end w439130.E.v902892
