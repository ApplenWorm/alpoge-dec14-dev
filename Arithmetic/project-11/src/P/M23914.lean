import P.M47533

open scoped BigOperators
noncomputable section
namespace w403962.w759676
open w357961 w357961.w560388.w846893 MvPolynomial

def w643796 {φ R : Type} [One R] (v : R) (u : φ → R) : ℕ → Option φ → R
  | 1, none => 1
  | 1, some f => u f
  | _, none => v
  | _, some _ => 1

def w737394 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι κ φ : Type) (n k k' : ℕ)
    (r : w300491 p κ (w330045 K n ι)) (τ : ι → ℝ) (γ : ℕ → ℝ)
    (v a g h t w ℓ : w330045 K n ι) (u : φ → w330045 K n ι)
    (𝒳 : Submodule K (w330045 K n ι)), 2 * k + 2 ≤ k' → 1 ≤ k →
    v - (1 + a * g) ∈ w439130.w783971 p K n k r * w271546 p _ K 1 k → a ∈ w271546 p _ K 1 1 →
    g ∈ w271546 p _ K 1 k → t ∈ w271546 p _ K 1 1 → w ∈ w271546 p _ K 1 1 → h ∈ w271546 p _ K 1 k →
    ℓ ∈ w271546 p _ K 1 1 → ℓ ∈ w271546 p _ K τ (γ 2) → 𝒳 ≤ w271546 p _ K 1 k → 𝒳 ≤ w271546 p _ K τ (γ 1) →
    (∀ f, ∀ X ∈ 𝒳, ∃ B ∈ w271546 p _ K 1 k, X - u f * B ∈ w271546 p _ K 1 k ∧
      X - u f * B ∈ w271546 p _ K τ (γ 0) ∧
      g * (X - u f * B) ∈ w439130.w783971 p K n k r * w271546 p _ K 1 k) →
    g * h ∈ (𝒳 ⊔ w439130.w783971 p K n k r) * w271546 p _ K 1 k → ℓ - (t * h + v * w) ∈
        w439130.w783971 p K n k r →
    ℓ ∈ w439130.null p K n k' r τ γ (w643796 v u) 3

def w558050 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] (n : ℕ),
    0 < n →
    (∀ F : MvPolynomial ι ℤ, w199037 p (fun _ : ι => n) K (MvPolynomial.map (Int.castRingHom K) F) =
      (aeval (w317477 p (fun _ : ι => n) K) F).coeff 0 ^ p ^ (n - 1)) ∧
    (∀ (κ : Type) (r : w300491 p κ (w330045 K n ι)) (k : ℕ) (i : κ), 1 ≤ k →
      (r i).coeff 0 ^ p ^ (n - 1) ∈ w439130.w783971 p K n k r) ∧
    (∀ (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ), 0 ≤ t₀ → (∀ l ∈ F.vars, τ l ≤ t₀) →
      w199037 p (fun _ : ι => n) K F ∈ w271546 p _ K τ (t₀ * F.totalDegree)) ∧
    ∀ (F : MvPolynomial ι K) (z : ι → ℤ),
      ev K _ (w664217 p K z) (w199037 p (fun _ : ι => n) K F) = eval (fun l => (z l : K)) F

def w579639 : Prop := ∀ (d : ℤ) (E : ℕ) (X : ℝ), d ≠ 0 → 0 ≤ X →
  ∃ a : ℤ, 0 < 1 + a * d ^ E ∧ X ≤ w439130.v023688 (1 + a * d ^ E) ∧
    w439130.v023688 (1 + a * d ^ E) ≤ X + E * w439130.v023688 d + 2 ∧ w439130.v023688 a ≤ X + 1

def w956705 : Prop :=
  ∀ (ι : Type) [Fintype ι] (F : MvPolynomial ι ℤ) (z : ι → ℤ) (k : ℕ) (A B : ℝ),
    F.totalDegree ≤ k → 0 ≤ A → 0 ≤ B → (∀ a, w439130.v023688 (F.coeff a) ≤ A) → (∀ l, w439130.v023688 (z l) ≤ B) →
      w439130.v023688 (eval z F) ≤ A + k * B + k * Fintype.card ι

abbrev w982162 (σ : Type) (κ : ℕ) : Type := {a : σ →₀ ℕ // a.degree = κ}

abbrev w922039 (α β σ : Type) (κ : ℕ) : Type :=
  (α ⊕ β) ⊕ (Fin 3 ⊕ w982162 σ κ ⊕ w982162 σ κ × w982162 σ κ ⊕
    w982162 σ κ × w982162 σ κ)

abbrev w150721 (β σ : Type) (κ : ℕ) : Type :=
  β ⊕ (Fin 2 ⊕ w982162 σ κ × w982162 σ κ)

def w542541 (k κ E k' m C a : ℕ) : ℕ :=
  (C + 1) * (k + 1) ^ 2 * (k * k' + κ * k + E * (k ^ 2 + 2) + k + 4) + 4 * m +
    2 * (k' + E + κ + 1) + a + 2

def v089293 {ι : Type} (k : ℕ) (F : MvPolynomial ι ℤ) : MvPolynomial (Option ι) ℤ :=
  ∑ a ∈ F.support, monomial (a.mapDomain some + Finsupp.single none (k - a.degree)) (F.coeff a)

def w452771 : Prop :=
  ∀ (ι : Type) [Fintype ι] (t : ι → ℚ) (B : ℝ), (∀ l, Height.logHeight₁ (t l) ≤ B) → 0 ≤ B →
    ∃ (N : ℤ) (x : ι → ℤ), 0 < N ∧ (∀ l, (x l : ℚ) = N * t l) ∧ w439130.v023688 N ≤ Fintype.card ι * B ∧
      (∀ l, w439130.v023688 (x l) ≤ Fintype.card ι * B) ∧
      ∀ q : ℕ, q.Prime → (∀ l, 0 ≤ padicValRat q (t l)) → ¬ (q : ℤ) ∣ N

def w437174 : Prop :=
  ∀ (φ : Type) [Fintype φ] (cls : Nat.Primes → φ) (a d : φ → ℤ) (b : ℤ), b ≠ 0 →
    (∀ f, a f ≠ 0 ∧ d f ≠ 0) → (∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) →
    ∃ u A B lam mu : φ → ℤ,
      (∀ f, 0 < u f ∧ A f * u f * b = B f * a f ∧ lam f * B f * d f + mu f * u f = 1 ∧
        w439130.v023688 (u f) ≤ w439130.v023688 (a f) ∧ w439130.v023688 (A f) ≤ w439130.v023688 (a f) ∧ w439130.v023688 (B f) ≤ w439130.v023688 b ∧
            w439130.v023688 (lam f) ≤ w439130.v023688 (a f) ∧
        w439130.v023688 (mu f) ≤ w439130.v023688 b + w439130.v023688 (d f) + 1) ∧
      Pairwise (fun f f' => IsCoprime (u f) (u f')) ∧
      ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤
        ∑ f, w439130.v023688 (u f)

def w886058 : Prop :=
  ∀ (φ : Type) [Fintype φ] (cls : Nat.Primes → φ) (x : φ → ℚ) (y : ℚ), (∀ f, x f ≠ 0) → y ≠ 0 →
    ∑ᶠ q : Nat.Primes, (padicValRat q (x (cls q) * y) : ℝ) * Real.log (q : ℕ) =
      (∑ᶠ q : Nat.Primes, (padicValRat q (x (cls q)) : ℝ) * Real.log (q : ℕ)) +
        Real.log |(y : ℝ)|

abbrev w436269 (σ ν φ : Type) : Type := Option (σ ⊕ ν) ⊕ Option φ ⊕ φ × Fin 3

abbrev w969789 (ζ φ : Type) : Type := Option φ × ζ ⊕ φ × Fin 2

section
variable {σ ν ζ φ : Type} [Fintype φ] [DecidableEq φ] (k a : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ)
  (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν)

def w818667 (σ ν : Type) (T : Finset φ) : MvPolynomial (w436269 σ ν φ) ℤ :=
  X (.inl none) * (∏ f : Option φ, X (.inr (.inl f))) * ∏ f ∈ T, X (.inr (.inr (f, 0)))

def w174927 (σ : Type) (f : Option φ) : MvPolynomial (w436269 σ ν φ) ℤ :=
  X (.inl (some (.inr (bi f))))

def w433497 : MvPolynomial (w436269 σ ν φ) ℤ :=
  rename .inl (v089293 k D) * (w174927 bi σ none * w818667 σ ν Finset.univ)

def w997255 : w969789 ζ φ → MvPolynomial (w436269 σ ν φ) ℤ
  | .inl (f, w) => rename .inl (v089293 k (b f w)) * (X (.inr (.inl f)) *
      w174927 bi σ none * w818667 σ ν Finset.univ)
  | .inr (f, i) => rename .inl (v089293 k D) * (w818667 σ ν (Finset.univ.erase f) *
      if i = 0 then X (.inr (.inr (f, 1))) * w174927 bi σ (some f) * X (.inr (.inl none)) ^ a
      else w174927 bi σ none * (1 - X (.inr (.inr (f, 2))) * X (.inr (.inr (f, 1))) *
          X (.inr (.inl (some f))) ^ a))

end

def w307324 (n k k' w205606 w351312 w187785 w162877 : ℕ) : ℕ :=
  8 * (n * k + 2) * (w187785 + 1) * (w205606 + w351312 + 2) ^ 2 * (k + 1) ^ 3 + k' + 2 * k + 2 * w162877 + n * k + 3

end w403962.w759676
