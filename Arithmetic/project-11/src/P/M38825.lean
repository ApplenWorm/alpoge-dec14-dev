import P.M18426

open scoped NNReal BigOperators
noncomputable section
namespace w403962.v288354
open w357961 w357961.w075803 w903466

variable {A : v746865} {d : v622112 A} {n : ℕ}

def w286576 (I : Finset v642603) (g : w354531) : Prop := ∃ K : Finset v642603, Disjoint I K ∧ Renaming g.1 K

def w672840 (S : w361980 d n) (I : Finset v642603) (y : A.M.F) (e m : ℝ) : Prop :=
  S.w992336 m fun P => ∃ (Γ : Type) (E : w131897 → Γ) (w : (A.res P).M.F), Indep E (w080701.w886509 I) ∧
    (∀ h : w354531, w205776 h E = E → h • w = w) ∧ dist (A.w420401 P y) w ≤ e

def w836350 (S : w361980 d n) {σ : Type} [Fintype σ] [DecidableEq σ] (F : σ → w226370) (y :
    A.M.F)
    (e p m : ℝ) : Prop :=
  S.w992336 m fun P => ∀ E : σ → w131897 → ZMod ((P : ℕ) ^ n), w239044 ((P : ℕ) ^ n) F E p →
    ∃ w : (A.res P).M.F, (∀ h : w354531, (∀ α, w205776 h (E α) = E α) → h • w = w) ∧ dist (A.w420401 P y) w ≤ e

def w202722 (S : w361980 d n) {σ : Type} [Fintype σ] [DecidableEq σ] (I : Finset v642603)
    (F : σ → w226370) (g : w354531) (p m : ℝ) : Prop :=
  S.w992336 m fun P => ∃ E : σ → w131897 → ZMod ((P : ℕ) ^ n), w239044 ((P : ℕ) ^ n) F E p ∧
    Indep (fun ω α => w205776 g⁻¹ (E α) ω) (w080701.w886509 I)

structure w175935 (S : w361980 d n) (I : Finset v642603) (Φ : A.M.F → ℝ) (a a' μ : ℝ) : Prop where
  box : ∀ y z : A.M.F, S.w623600 y → S.w623600 z → Φ y + Φ z - μ ≤ Φ (y ⊞₂ z)
  inv : ∀ (g : w354531) (y : A.M.F), w286576 I g → S.w623600 y → Φ y - a' * w225675 y.w219048 ≤ Φ (g • y)
  le : ∀ y : A.M.F, S.w623600 y → Φ y ≤ a * w225675 y.w219048

def w085547 : Prop :=
  ∀ {Γ : Type} (E : w131897 → Γ) (I K K' : Finset v642603) (g : w354531), Disjoint I (K ∪ K') → Disjoint K' K →
    DependsOn E ((I ∪ K : Finset v642603) : Set v642603) → w080701.w617952 g K K' →
      Indep E (w080701.w886509 I) →
    Indep (w205776 g E) E ∧ Indep (w080701.v908891 (w205776 g E) E) (w080701.w886509 I)

def w770487 : Prop :=
  ∀ {X : Type} [MetricSpace X] [MulAction w354531 X] [IsIsometricSMul w354531 X] {Γ : Type} (E : w131897 → Γ)
    (w : X) (g g' : w354531), (∀ h : w354531, w205776 h E = E → h • w = w) → Indep (w205776 g E) E →
    Indep (w205776 g' E) E → dist w (g • w) = dist w (g' • w)

def w874709 : Prop :=
  ∀ {A : v746865} (y : A.M.F), A.w152852 y → ∀ N : Finset v642603, ∃ (g : w354531)
    (N' : Finset v642603), Disjoint N N' ∧ dist y (g • y) ^ 2 = 2 * w225675 y.w219048 ^ 2 ∧
    ∀ {Γ : Type} (E : w131897 → Γ), DependsOn E (N : Set v642603) → DependsOn (w205776 g E) (N' : Set v642603)

def w620093 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) (I : Finset v642603) (y : A.M.F) (e m : ℝ),
    S.w623600 y → w672840 S I y e m → 0 ≤ e → m + 2 * S.w068945 < S.w473136.card →
    ∃ g : w354531, w286576 I g ∧ w225675 (y ⊞₂ g • y).w219048 ≤ Real.sqrt 2 * w225675 y.w219048 + (4 * e +
        S.w675907) ∧
      w672840 S I (y ⊞₂ g • y) (2 * e + S.w675907) (m + S.w068945)

def w336028 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) (I : Finset v642603) (Φ : A.M.F → ℝ) (a a'
      μ : ℝ),
    w175935 S I Φ a a' μ → 0 ≤ a → 0 ≤ a' → 0 ≤ μ → 0 ≤ S.w068945 → ∀ (j : ℕ) (y : A.M.F) (ρ :
        ℕ)
      (D e m : ℝ), A.w152852 y → w904492.w327685 y ρ → d.D y ≤ D → 2 ^ j * ρ ≤ S.w128037 →
      2 ^ j * (D + 2 * S.w888671 * (S.w128037 : ℝ) ^ 2) ≤ S.w710886 → w672840 S I y
          e m → 0 ≤ e →
      m + 2 * j * S.w068945 < S.w473136.card →
      Φ y ≤ (a / Real.sqrt 2 ^ j + 2 * a') * w225675 y.w219048 + 4 * j * (a + 2 * a') * (e +
          S.w675907) + μ

def w828994 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) (I : Finset v642603) (y : A.M.F) (e m e' m'
      : ℝ),
    w672840 S I y e m → e ≤ e' → m ≤ m' → w672840 S I y e' m'

def w927243 : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (V : σ → w226370) (I I' : Finset
      v642603)
    (E₀ : σ → w131897 → ZMod q) (p : ℝ), (∀ α, DependsOn (V α) (I' : Set v642603)) → Disjoint I I' →
    w239044 q V E₀ p →
      ∃ E : σ → w131897 → ZMod q, w239044 q V E p ∧ Indep (fun ω α => E α ω) (w080701.w886509 I)

def w283939 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (I : Finset v642603) (F : σ → w226370) (g : w354531) (y : A.M.F) (e p m m' : ℝ), w836350 S F y e p m
        →
    w202722 S I F g p m' → w672840 S I (g⁻¹ • y) e (m + m')

def w708055 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    {τ : Type} [Fintype τ] [DecidableEq τ] (F : σ → w226370) (Z : τ → w226370) (w :
        w982958.w636742 A n τ) (y : A.M.F)
      (e p m m' : ℝ) (Φ : ∀ P : Nat.Primes, (σ → ZMod ((P : ℕ) ^ n)) →+ (τ → ZMod ((P : ℕ) ^ n))),
    w982958.w122264 S Z w y e p m → w982958.w644071 S w → S.w992336 m'
        (fun P => Function.Surjective (Φ P) ∧
      ∀ ω, Φ P (fun α => (F α ω : ZMod ((P : ℕ) ^ n))) = fun β => (Z β ω : ZMod ((P : ℕ) ^ n))) →
    w836350 S F y e p (m + m')

def w580611 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → w226370) (y y' : A.M.F) (e e' p m m' : ℝ), w836350 S F y e p m → w836350 S F y' e' p
        m' →
    S.w623600 y → S.w623600 y' → w836350 S F (y ⊞₂ y') (e + e' + S.w675907) p (m + m' +
        S.w068945)

def w457864 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → w226370) (y : A.M.F) (e p m : ℝ) (ξ : ℝ≥0), w836350 S F y e p m →
    w836350 S F (ξ • y) (ξ * e) p m

def w219191 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → w226370) (y y' : A.M.F) (e e' p m : ℝ), w836350 S F y e p m → dist y' y ≤ e' →
    w836350 S F y' (e + e') p m

def w531816 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → w226370) (y : A.M.F) (e p m e' p' m' : ℝ), w836350 S F y e p m → e ≤ e' → p' ≤ p → m
        ≤ m' →
    w836350 S F y e' p' m'

def w251320 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → w226370) (y : A.M.F) (e p m : ℝ) (φ : ℝ → ℝ) (hφ : w357961.w560912.w143928 φ), LipschitzWith 1
        φ →
    w836350 S F y e p m → w836350 S F (w357961.w560912.comp φ hφ y) e p m

def w131529 : Prop :=
  w085547 ∧ w770487 ∧ w874709 ∧ w620093 ∧ w336028 ∧ w828994 ∧
    w927243 ∧ w283939 ∧ w708055 ∧ w580611 ∧ w457864 ∧ w219191 ∧
    w531816 ∧ w251320

end w403962.v288354
