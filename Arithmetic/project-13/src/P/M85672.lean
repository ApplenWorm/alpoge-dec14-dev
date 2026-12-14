import P.M91498

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.v234420
open w357961 w357961.w075803 w903466 w439130.E.v208099

def w832501 : Prop :=
  ∀ {Γ : Type} (E : w131897 → Γ) (I K K' : Finset v642603) (g : w354531), Disjoint I (K ∪ K') → Disjoint K' K →
    DependsOn E ((I ∪ K : Finset v642603) : Set v642603) → w080701.w617952 g K K' →
        Indep E (w080701.w886509 I) →
    Indep (w205776 g E) E ∧ Indep (w080701.v908891 (w205776 g E) E) (w080701.w886509 I)

def w487066 : Prop :=
  ∀ {X : Type} [MetricSpace X] [MulAction w354531 X] [IsIsometricSMul w354531 X] {Γ : Type} (E : w131897 → Γ)
      (w : X) (g g' : w354531),
    (∀ h : w354531, w205776 h E = E → h • w = w) → Indep (w205776 g E) E → Indep (w205776 g' E) E → dist w (g • w) =
        dist w (g' • w)

def w686943 : Prop :=
  ∀ {A : v746865} (y : A.M.F), A.w152852 y → ∀ N : Finset v642603, ∃ (g : w354531) (N' : Finset v642603),
      Disjoint N N' ∧
    dist y (g • y) ^ 2 = 2 * w225675 y.w219048 ^ 2 ∧
    ∀ {Γ : Type} (E : w131897 → Γ), DependsOn E (N : Set v642603) → DependsOn (w205776 g E) (N' : Set v642603)

def w143386 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) (I : Finset v642603) (y : A.M.F) (e m : ℝ),
    S.w135607 y → v735472 S I y e m → 0 ≤ e → m + 2 * S.w456622 < S.W.card →
    ∃ g : w354531, w846758 I g ∧ w225675 (y ⊞₂ g • y).w219048 ≤ Real.sqrt 2 * w225675 y.w219048 + (4 * e + S.v159054) ∧
      v735472 S I (y ⊞₂ g • y) (2 * e + S.v159054) (m + S.w456622)

def w901559 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) (I : Finset v642603) (Φ : A.M.F → ℝ) (a a' μ : ℝ),
    v494048 S I Φ a a' μ → 0 ≤ a → 0 ≤ a' → 0 ≤ μ → 0 ≤ S.w456622 →
    ∀ (j : ℕ) (y : A.M.F) (ρ : ℕ) (D e m : ℝ), A.w152852 y → w904492.w327685 y ρ → d.D y ≤ D →
        2 ^ j * ρ ≤ S.w392597 →
      2 ^ j * (D + 2 * S.c₀ * (S.w392597 : ℝ) ^ 2) ≤ S.w806956 → v735472 S I y e m → 0 ≤ e →
          m + 2 * j * S.w456622 < S.W.card →
      Φ y ≤ (a / Real.sqrt 2 ^ j + 2 * a') * w225675 y.w219048 + 4 * j * (a + 2 * a') * (e + S.v159054) + μ

def w073162 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) (I : Finset v642603) (y : A.M.F) (e m e' m' : ℝ),
    v735472 S I y e m → e ≤ e' → m ≤ m' → v735472 S I y e' m'

def w834185 : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (V : σ → v936915) (I I' : Finset v642603)
      (E₀ : σ → w131897 → ZMod q)
    (p : ℝ), (∀ α, DependsOn (V α) (I' : Set v642603)) → Disjoint I I' → w395727 q V E₀ p →
    ∃ E : σ → w131897 → ZMod q, w395727 q V E p ∧ Indep (fun ω α => E α ω) (w080701.w886509 I)

def w364386 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (I : Finset v642603) (F : σ → v936915)
    (g : w354531) (y : A.M.F) (e p m m' : ℝ), w836350 S F y e p m → v810589 S I F g p m' →
        v735472 S I (g⁻¹ • y) e (m + m')

def w430865 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ]
    (F : σ → v936915) (Z : τ → v936915) (w : w185028 A n τ) (y : A.M.F) (e p m m' : ℝ)
    (Φ : ∀ P : Nat.Primes, (σ → ZMod ((P : ℕ) ^ n)) →+ (τ → ZMod ((P : ℕ) ^ n))),
    w674812 S Z w y e p m → w852154 S w →
    S.w953472 m' (fun P => Function.Surjective (Φ P) ∧
      ∀ ω, Φ P (fun α => (F α ω : ZMod ((P : ℕ) ^ n))) = fun β => (Z β ω : ZMod ((P : ℕ) ^ n))) →
    w836350 S F y e p (m + m')

def w941150 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (F : σ → v936915) (y y' : A.M.F)
    (e e' p m m' : ℝ), w836350 S F y e p m → w836350 S F y' e' p m' → S.w135607 y → S.w135607 y' →
    w836350 S F (y ⊞₂ y') (e + e' + S.v159054) p (m + m' + S.w456622)

def w457864 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (F : σ → v936915) (y : A.M.F)
    (e p m : ℝ) (ξ : ℝ≥0), w836350 S F y e p m → w836350 S F (ξ • y) (ξ * e) p m

def w219191 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (F : σ → v936915) (y y' : A.M.F)
    (e e' p m : ℝ), w836350 S F y e p m → dist y' y ≤ e' → w836350 S F y' (e + e') p m

def w531816 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (F : σ → v936915) (y : A.M.F)
    (e p m e' p' m' : ℝ), w836350 S F y e p m → e ≤ e' → p' ≤ p → m ≤ m' → w836350 S F y e' p' m'

def w251320 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (F : σ → v936915) (y : A.M.F)
    (e p m : ℝ) (φ : ℝ → ℝ) (hφ : w357961.w560912.w143928 φ), LipschitzWith 1 φ →
    w836350 S F y e p m → w836350 S F (w357961.w560912.comp φ hφ y) e p m

def w793453 : Prop :=
  w832501 ∧ w487066 ∧ w686943 ∧ w143386 ∧ w901559 ∧ w073162 ∧
  w834185 ∧ w364386 ∧ w430865 ∧ w941150 ∧ w457864 ∧ w219191 ∧ w531816 ∧
      w251320

end w439130.E.v234420
