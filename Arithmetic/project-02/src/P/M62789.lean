import P.M71104

noncomputable section

namespace w439130.w893729.Loc

open Module w902588 Val
open scoped NNReal Classical

set_option linter.unusedVariables false

def w020313 : Prop := ∀ (k ι J : Type) [Field k] [Fintype ι] [DecidableEq ι] [Fintype J] (β : Valuation k ℝ≥0)
  (A : Matrix ι J k) (B : Matrix J ι k), (∀ i j, β (A i j) ≤ 1) → (A * B).det ≠ 0 →
    ∃ σ : ι → J, Function.Injective σ ∧ β (A * B).det ≤ β (B.submatrix σ id).det

def v516805 : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (s r n : ℕ) (b : Fin s → k) (u : Fin r → Fin s → k)
  (Λ : Fin n → Fin s × Fin s → k) (θ : ℝ), 0 ≤ θ → (∀ j π, β (Λ j π) ≤ 1) →
  (∀ a j, β (∑ π, v836415 b (u a) π * Λ j π) ≤ Real.exp θ) → ∀ (q : ℕ) (σ : Fin q → Fin r) (τ : Fin q → Fin n),
    β (Matrix.of fun i j => ∑ π, v836415 b (u (σ i)) π * Λ (τ j) π).det ≤
      Real.exp (θ + v798554 (v115716 β) b u r - v798554 (v115716 β) b u 1)

def w535915 : Prop := ∀ (Ω V ι : Type) [Field Ω] [AddCommGroup V] [Module Ω V] [Fintype ι] (b : Valuation Ω ℝ≥0)
  (ν : V → ℝ≥0) (W : Submodule Ω V) (ξ : ι → V →ₗ[Ω] Ω), v885827 b ν W →
    v885827 b (ν ⊔ fun v => Finset.univ.sup fun a => b (ξ a v)) W

def w480642 : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (q r : ℕ) (m : Fin r → Fin q → k),
  (∀ a j, β (m a j) ≤ 1) → (∀ c : Fin q → k, (∀ j, β (c j) ≤ 1) → (∀ a, β (∑ j, c j * m a j) < 1) → ∀ j, β (c j) < 1) →
    ∃ σ : Fin q → Fin r, β (Matrix.of fun i j => m (σ i) j).det = 1

def w131992 : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0)
  (W : Submodule Ω V) (r : ℕ) (ξ : Fin r → V →ₗ[Ω] Ω) (y : ℝ), v885827 b ν W → (∀ (q : ℕ) (σ : Fin q → Fin r)
    (e : Fin q → V), (∀ j, e j ∈ W ∧ ν (e j) ≤ 1) → b (Matrix.of fun i j => ξ (σ i) (e j)).det ≤ Real.exp y) →
      drop ν (ν ⊔ fun v => Finset.univ.sup fun a => b (ξ a v)) W ≤ y

def w615724 : Prop := ∀ (L ι : Type) [Field L] [Infinite L] [Fintype ι] (m : ι → ι → L), (∀ i, m i i ≠ 0) →
  ∃ l : ι → L, ∀ j, ∑ i, l i * m i j ≠ 0

def w638648 : Prop := w491454 fun L Ω F _ _ _ _ _ _ X b S M => ∀ n : ℕ,
  (∀ q, q ∈ v142819 X b n ↔ ∀ β, q * M.gen X β ^ n ∈ M.v129527 β) ∧ v885827 b (w460837 X n b) (X.R n 0) ∧
  v248192 (v115716 b) (v142819 X b n) ⊆ v142819 X b n ∧ ∀ n', v347419 (v142819 X b n) (v142819 X b n') ⊆ v142819 X b (n + n')

def v156845 : Prop := w491454 fun L Ω F _ _ _ _ _ _ X b S M => ∀ β, (∀ a, w360801 M (S.w224517 β) a ↔ w360801 M β a) ∧ w360801 M β 0 ∧
  (∀ a a', w360801 M β a → w360801 M β a' → w360801 M β (a + a')) ∧ (∀ a ∈ M.v129527 β, ∀ a', w360801 M β a' → w360801 M β (a * a')) ∧
  (∀ a, w360801 M β a → a ∈ M.v129527 β ∧ M.ev β a = 0) ∧ (∀ c : Ω, b c ≤ 1 → ∀ a ∈ M.v129527 β, c • a ∈ M.v129527 β) ∧
  (∀ a ∈ M.v129527 β, ∀ a' ∈ M.v129527 β, M.ev β (a + a') = M.ev β a + M.ev β a' ∧ M.ev β (a * a') = M.ev β a * M.ev β a') ∧
  (β ∈ S.v259673 → ∀ a ∈ M.v129527 β, ∀ a' ∈ M.v129527 β, M.red β.1 (M.par β * a + M.par (S.w224517 β) * a') =
    M.red β.1 (M.par β) * M.red β.1 a)

def w693077 : Prop := w491454 fun L Ω F _ _ _ _ _ _ X b S M => ∀ β ∈ S.v259673, ∃ l : F →ₗ[Ω] Ω, l 1 = 1 ∧ ∀ a ∈ M.v129527 β,
  b (l a - algebraMap L Ω (M.ev β a)) < 1 ∧ (w360801 M β a ↔ b (l a) ≤ M.v (S.w224517 β).1 (M.par β))

def w777685 : Prop := w491454 fun L Ω F _ _ _ _ _ _ X b S M => ∀ β ∈ S.v259673, ∀ h ∈ M.v129527 β, ∀ μ : Ω,
  M.v (S.w224517 β).1 h ≤ b μ → ∃ g ∈ M.v129527 β, ∃ a ∈ M.v129527 β, h = μ • g + M.par β * a

def w132905 : Prop := w491454 fun L Ω F _ _ _ _ _ _ X b S M => ∀ β, ∀ a ∈ M.v129527 β, M.gen X β * X.D a ∈ M.v129527 β ∧
  (β ∈ S.v259673 → w360801 M β (M.gen X β * X.D a))

def w616346 : Prop := w491454 fun L Ω F _ _ _ _ _ _ X b S M => ∀ β, ∀ a ∈ M.v129527 β,
  (β.2.v121985 (M.red β.1 a) = 1 → w564828 β (M.red β.1 (M.gen X β * X.D a))) ∧
  (β ∈ S.v259673 → β.2.v494659 2 (M.red β.1 a) → β.2.v494659 2 (M.red β.1 (M.gen X β * X.D a)))

def w277303 : Prop := w491454 fun L Ω F _ _ _ _ _ _ X b S M =>
  (∀ φ ∈ v248192 (v115716 b) (w374760 X b), φ ∈ v142819 X b 15 ∧ ∀ β ∈ S.v259673, w360801 M β (φ * M.gen X β ^ 15)) ∧
  ∀ a ∈ v142819 X b 7, ∀ a' ∈ v142819 X b 7, ∀ β, (β.2.val (v951689 X M 7 β a) ≠ 0 → β.2.v121985 (v951689 X M 7 β a') = 1 →
    w564828 β (v951689 X M 15 β (a * X.D a' - a' * X.D a))) ∧
    (β ∈ S.v259673 → β.2.v494659 2 (v951689 X M 7 β a') → β.2.v494659 2 (v951689 X M 15 β (a * X.D a' - a' * X.D a)))

def w984792 : Prop := ∀ (L : Type) [Field L] (S : w753444 L) (E : Finset S.w931005) (n : ℤ) (l : S.w931005 → L), S.w252693 →
  E ⊆ S.w076362 → (∀ β ∈ E, S.w278090 β ∉ E) → 2 ≤ n → ∃ y ∈ S.w380327 n 0, ∀ β ∈ E, β.2.val (y β.1 * S.gen β ^ n) = l β

def w644186 : Prop := ∀ (L : Type) [Field L] (S : w753444 L) (γ : S.w931005) (n : ℤ), 0 < S.d γ.1 →
  (3 ≤ n → γ ∉ S.v259673 → ∃ y ∈ S.w380327 n 0, γ.2.val (y γ.1 * S.gen γ ^ n) ≠ 0) ∧
  (7 ≤ n → ∃ y ∈ S.w380327 n 0, γ.2.v121985 (y γ.1 * S.gen γ ^ n) = 1 ∧ ∀ β ∈ S.v259673, β ≠ γ → β.2.v494659 2 (y β.1 * S.gen β ^ n))

def w130790 : Prop := ∀ (L : Type) [Field L] (S : w753444 L) (γ : S.w931005) (n : ℤ), S.w252693 → 3 ≤ n →
  ∃ y ∈ S.w380327 n 0, γ.2.val (y γ.1 * S.gen γ ^ n) ≠ 0

def w638417 : Prop := w381578 fun L Ω F _ _ _ _ _ _ X b S M => S.w252693 → ∀ n : ℕ,
  (3 ≤ n → ∀ γ : S.w931005, ∃ s ∈ v142819 X b n, γ.2.val (v951689 X M n γ s) ≠ 0) ∧
  (2 ≤ n → ∀ E ⊆ S.w076362, (∀ β ∈ E, S.w278090 β ∉ E) → ∀ l : S.w931005 → L, ∃ s ∈ v142819 X b n,
    ∀ β ∈ E, β.2.val (v951689 X M n β s) = l β) ∧
  (7 ≤ n → ∀ γ : S.w931005, 0 < S.d γ.1 → ∃ s ∈ v142819 X b n, γ.2.v121985 (v951689 X M n γ s) = 1 ∧
    ∀ β ∈ S.v259673, β ≠ γ → β.2.v494659 2 (v951689 X M n β s))

def v307400 : Prop := w381578 fun L Ω F _ _ _ _ _ _ X b S M => S.w252693 → ∀ n ≥ 2, ∀ E, w960669 S E → ∀ β ∈ E,
  ∃ g ∈ v142819 X b n, ∀ β' ∈ E, w360801 M β' (g * M.gen X β' ^ n - if β' = β then 1 else 0)

def w211095 : Prop := w491454 fun L Ω F _ _ _ _ _ _ X b S M => S.w252693 → ∀ μ : Ω, μ ≠ 0 → b μ < 1 →
  (∀ β ∈ S.v259673, w553964 (b μ) < M.v725453 β) → ∃ (S' : w753444 L) (M' : w289150 Ω F S') (T : Set S'.ι),
    w690427 b M' ∧ w279396 M' T (w553964 (b μ))

def w962188 : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra Ω F] (S S' : w753444 L) (M : w289150 Ω F S)
  (M' : w289150 Ω F S') (e : M'.v200799 M) (T : Set S.ι), (∀ i ∈ T, S.val i = 2) →
  (∀ β, e.up (S'.w224517 β) = S.next T (e.up β)) → (∀ i', e.ι i' ∉ T) →
    (∀ β, β ∈ S'.v259673 ↔ e.up β ∈ S.v259673) ∧ ∀ i, S'.d i = S.d (e.ι i)

def w704938 : Prop := w491454 fun L Ω F _ _ _ _ _ _ X b S M => ∀ T (μ : Ω), μ ≠ 0 → b μ < 1 → w279396 M T (w553964 (b μ)) →
  ∃ (S' : w753444 L) (M' : w289150 Ω F S') (E : Finset S'.w931005), w690427 b M' ∧ w943029 b M' E μ

def w199237 : Prop := w423212 fun L Ω F _ _ _ _ _ _ X b => 2 ≤ w236986 Ω F → ∀ η > (0 : ℝ),
  ∃ (S : w753444 L) (M : w289150 Ω F S) (E : Finset S.w931005) (μ : Ω), w887255 X b M ∧ w943029 b M E μ ∧ w553964 (b μ) ≤ η

def w312558 : Prop := w491454 fun L Ω F _ _ _ _ _ _ X b S M => ∀ (E : Finset S.w931005) (c : S.w931005 → Ω) (C : E → v468098 L Ω F)
  (I : S.w293591 C) sp p, S.w469873 E → (∀ e : E, v916798 b M e.1 (c e.1) (C e)) → w465801 M I sp p → w690427 b (M.v955376 I sp p) →
    (∀ β, (M.v955376 I sp p).gen X (S.w570199 C β) = M.gen X β) ∧ ∀ e : E, ∀ a ∈ M.v129527 e.1,
      w360801 (M.v955376 I sp p) (S.w570199 C e.1) a ↔ ∃ e₀, b e₀ ≤ b (c e.1) ∧ w360801 M e.1 (a - algebraMap Ω F e₀)

def w115102 : Prop := w491454 fun L Ω F _ _ _ _ _ _ X b S M => ∀ (E : Finset S.w931005) (c : S.w931005 → Ω) (C : E → v468098 L Ω F)
  (I : S.w293591 C) sp p, S.w469873 E → (∀ e : E, v916798 b M e.1 (c e.1) (C e)) → w465801 M I sp p → ∀ (e : E) l (n : ℕ),
    ∀ s, s * M.gen X e.1 ^ n ∈ M.v129527 e.1 → e.1.2.val (v951689 X M n e.1 s) ≠ 0 →
      (S.v175610 C e l).2.val (v951689 X (M.v955376 I sp p) n (S.v175610 C e l) s) ≠ 0

def w050331 : Prop := w491454 fun L Ω F _ _ _ _ _ _ X b S M => ∀ (P : Finset S.w931005) (c : S.w931005 → Ω), w740853 X b M P →
  S.w469873 P → (∀ β ∈ P, M.w698470 b β (c β)) → ∃ (S' : w753444 L) (M' : w289150 Ω F S') (P' : Finset S'.w931005),
    w740853 X b M' P' ∧ ∀ φ, φ ∈ w717762 X b M' P' ↔ φ ∈ v142819 X b 2 ∧
      ∀ β ∈ P, ∃ e, b e ≤ b (c β) ∧ w360801 M β (φ * M.gen X β ^ 2 - algebraMap Ω F e)

def w076954 : Prop := w491454 fun L Ω F _ _ _ _ _ _ X b S M => S.w252693 → ∀ β ∈ S.w076362, M.v725453 (S.w278090 β) < M.v725453 β →
  ∀ k, ∀ t ∈ v142819 X b k, w360801 M β (t * M.gen X β ^ k) → (S.w278090 β).2.v121985 (v951689 X M k (S.w278090 β) t) = 1 →
    ∀ γ : S.w931005, γ.1 = (S.w224517 β).1 →
      M.v276258 Ω γ (t * M.gen X γ ^ k) = if γ = S.w224517 β then 1 else if γ = S.w224517 (S.w278090 β) then -1 else 0

def w447486 : Prop := w491454 fun L Ω F _ _ _ _ _ _ X b S M => S.w252693 → ∀ β ∈ S.w076362, M.v725453 (S.w278090 β) < M.v725453 β →
  ∀ k, ∀ t ∈ v142819 X b k, w360801 M β (t * M.gen X β ^ k) → (S.w278090 β).2.v121985 (v951689 X M k (S.w278090 β) t) = 1 →
    ∀ μ : Ω, M.v725453 (S.w278090 β) = w553964 (b μ) →
      (∀ γ : S.w931005, γ.1 = (S.w224517 β).1 → γ ≠ S.w224517 β → ∃ u ∈ M.v129527 γ, algebraMap Ω F μ = t * M.gen X γ ^ k * u) ∧
      ∃ a ∈ M.v129527 β, ∃ g ∈ M.v129527 β, M.ev β g ≠ 0 ∧ t * M.gen X β ^ k = M.par β * a + M.par (S.w224517 β) * μ • g

def w072489 : Prop := w381578 fun L Ω F _ _ _ _ _ _ X b S M => S.w252693 → ∀ Z : Finset S.w931005, (∀ γ ∈ Z, 0 < S.d γ.1) →
  ∃ s ∈ v248192 (v115716 b) (w374760 X b), (∀ γ ∈ Z, w564828 γ (v951689 X M 15 γ s)) ∧ ∀ β ∈ S.v259673, β ∉ Z → β.2.v494659 2 (v951689 X M 15 β s)

def w147839 : Prop := w381578 fun L Ω F _ _ _ _ _ _ X b S M => S.w252693 → ∀ E ⊆ S.w076362,
  ∃ s ∈ v248192 (v115716 b) (w374760 X b), ∃ t ∈ v248192 (v115716 b) (w374760 X b), w566199 X b M E 15 s t

def v129817 : Prop := w491454 fun L Ω F _ _ _ _ _ _ X b S M => ∀ E μ k s t, w943029 b M E μ → w566199 X b M E k s t →
  ∀ γ, ∀ a ∈ M.v129527 γ, (γ ∈ E ∨ S.w224517 γ ∈ E → w360801 M γ a) → w869807 X M γ k s t (μ • a)

def w253815 : Prop := w491454 fun L Ω F _ _ _ _ _ _ X b S M => S.w252693 → ∀ k n, k + 2 ≤ n → ∀ s ∈ v142819 X b k,
  ∀ t ∈ v142819 X b k, s ≠ 0 → ∀ μ : Ω, b μ ≤ 1 → (∀ γ ∉ S.v259673, w869807 X M γ k s t (algebraMap Ω F μ)) →
    ∀ f, (∀ γ, w869807 X M γ k s t (f * M.gen X γ ^ (k + n))) →
      ∃ u ∈ v142819 X b n, ∃ v ∈ v142819 X b n, μ • f = s * u + t * v

def Span : Prop := w381578 fun L Ω F _ _ _ _ _ _ X b S M => ∀ E μ, w943029 b M E μ → ∀ f ∈ v142819 X b 32,
  (∀ β ∈ E, w360801 M β (f * M.gen X β ^ 32)) → μ ^ 2 • f ∈ v248192 (v115716 b) (v347419 (w374760 X b) (v142819 X b 17))

def w168252 : Prop := w381578 fun L Ω F _ _ _ _ _ _ X b S M => S.w252693 → ∀ E, w960669 S E → ∀ A ⊆ v142819 X b 2,
  ∀ φ ∈ v142819 X b 2, (∀ β ∈ E, ∃ a ∈ v248192 (v115716 b) A, w360801 M β ((φ - a) * M.gen X β ^ 2)) → ∀ g ∈ v142819 X b 30,
    ∃ f ∈ v142819 X b 32, (∀ β ∈ E, w360801 M β (f * M.gen X β ^ 32)) ∧ φ * g - f ∈ v248192 (v115716 b) (v347419 A (v142819 X b 30))

def v751885 : Prop := w381578 fun L Ω F _ _ _ _ _ _ X b S M => ∀ E μ, w943029 b M E μ → ∀ A ⊆ v142819 X b 2, A.Finite →
  ∃ (S' : w753444 L) (M' : w289150 Ω F S') (P : Finset S'.w931005), w740853 X b M' P ∧ A ⊆ w717762 X b M' P ∧
    ∀ φ ∈ w717762 X b M' P, ∀ β ∈ E, ∃ a ∈ v248192 (v115716 b) A, w360801 M β ((μ • φ - a) * M.gen X β ^ 2)

def w839363 : Prop := w423212 fun L Ω F _ _ _ _ _ _ X b => 2 ≤ w236986 Ω F → ∀ A ⊆ v142819 X b 2, A.Finite → ∀ η > (0 : ℝ),
  ∃ (S : w753444 L) (M : w289150 Ω F S) (P : Finset S.w931005) (μ : Ω), w740853 X b M P ∧ μ ≠ 0 ∧ b μ ≤ 1 ∧ w553964 (b μ) ≤ η ∧
    A ⊆ w717762 X b M P ∧ ∀ φ ∈ w717762 X b M P, ∀ g ∈ v142819 X b 30,
      μ • (φ * g) ∈ v248192 (v115716 b) (v347419 (w374760 X b) (v142819 X b 17) ∪ v347419 A (v142819 X b 30))

def w204233 : Prop := w491454 fun L Ω F _ _ _ _ _ _ X b S M => ∀ P ⊆ S.v259673,
  v885827 b (v386819 b (w717762 X b M P)) (X.R 2 0) ∧
    ∀ q ∈ X.R 2 0, v386819 b (w717762 X b M P) q ≤ 1 ↔ q ∈ w717762 X b M P

def v033284 : Prop := w491454 fun L Ω F _ _ _ _ _ _ X b S M => ∀ P, w740853 X b M P → ∀ (n : ℕ) (G : Fin n → F)
  (c : Fin n → Ω) (κ : Ω), κ ≠ 0 → b κ ≤ 1 → (∀ j, c j ≠ 0 ∧ b (c j) ≤ 1 ∧ c j • G j ∈ w717762 X b M P) →
    (∀ q ∈ v142819 X b 2, κ • q ∈ v248192 (v115716 b) (.range G)) → ∑ β ∈ P, M.v725453 β ≤ n * w553964 (b κ) + ∑ j, w553964 (b (c j))

def w224883 : Prop := w000803 fun L Ω F _ _ _ _ _ X β s b => ∀ (r : ℕ) (u : Fin r → Fin s → Ω)
  (ξ : Fin r → F →ₗ[Ω] Ω) (S : w753444 L) (M : w289150 Ω F S) (P : Finset S.w931005) (θ : ℝ), 0 ≤ θ → w740853 X β M P →
  (∀ a, ∀ η ∈ X.R 2 0, ξ a η = v908891 X b (u a) η) → (∀ η ∈ w717762 X β M P, ∀ a, β (ξ a η) ≤ Real.exp θ) →
    drop (v386819 β (w717762 X β M P)) (v386819 β (w717762 X β M P) ⊔ fun η => Finset.univ.sup fun a => β (ξ a η))
      (X.R 2 0) ≤ θ + v798554 (v115716 β) b u r - v798554 (v115716 β) b u 1

def w816080 : Prop := w000803 fun L Ω F _ _ _ _ _ X β s b => ∀ (w n : ℕ) (e : Fin n → F) (δ : ℝ) (κ : Ω), 0 < w →
  β κ * Real.exp δ ≤ 1 → w623087 (v115716 β) X b w e δ →
    (∀ j, κ • e j ∈ v142819 X β w) ∧ ∀ q ∈ v142819 X β w, κ • q ∈ v248192 (v115716 β) (.range e)

def v388836 : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (g ν : ℕ)
  (G : ∀ w, Fin (dim g w) → F) (q q' κ μ : Ω) (φ : F), b κ ≤ 1 → b μ ≤ 1 → b q' ≤ b q →
  (∀ w ∈ ({2, 7, 17, 30, 32} : Finset ℕ), (∀ j, κ • G w j ∈ v142819 X b w) ∧
    ∀ f ∈ v142819 X b w, κ • f ∈ v248192 (v115716 b) (.range (G w))) → v347419 (v142819 X b 2) (v142819 X b 30) ⊆ v142819 X b 32 →
  φ ∈ v142819 X b 2 → (∀ f ∈ v142819 X b 30, μ • (φ * f) ∈ v248192 (v115716 b) (v347419 (w374760 X b) (v142819 X b 17) ∪
    v347419 (.range fun j : Fin (dim g 2) => (if ν ≤ j then κ else q' * κ) • G 2 j) (v142819 X b 30))) →
      (μ * κ ^ 4) • φ ∈ v737671 (v115716 b) X 7 17 G q ν

def w899683 : Prop := w020313
def w265694 : Prop := w099325 → w020313 → v516805
def w760067 : Prop := w900823 → w535915
def w468076 : Prop := w480642
def w875787 : Prop := w900823 → w535915 → w480642 → w131992
def w262485 : Prop := w615724
def w722671 : Prop := v483322 → w638648
def w132177 : Prop := v483322 → v156845
def w529741 : Prop := v483322 → v156845 → w693077
def w115443 : Prop := v483322 → v156845 → w777685
def w604894 : Prop := v483322 → v156845 → w132905
def w904589 : Prop := v483322 → w616346
def w062037 : Prop := v483322 → w638648 → v156845 → w132905 → w616346 → w277303
def w517339 : Prop := v483322 → w984792
def w461620 : Prop := v483322 → w644186
def w417940 : Prop := v483322 → w984792 → w644186 → w130790
def w610716 : Prop := v483322 → w984792 → w644186 → w130790 → w638417
def w392872 : Prop := v483322 → w638648 → v156845 → w693077 → w638417 → v307400
def w386224 : Prop := v483322 → w211095
def w539146 : Prop := w784177 → w962188
def w948755 : Prop := v483322 → w962188 → w704938
def w587350 : Prop := v483322 → w211095 → w704938 → w199237
def w729714 : Prop := v483322 → v156845 → w693077 → w312558
def w238719 : Prop := v483322 → w115102
def w123414 : Prop := v483322 → w638648 → w312558 → w115102 → w050331
def w649494 : Prop := v483322 → w638648 → v156845 → w076954
def w696078 : Prop := v483322 → w638648 → v156845 → w777685 → w076954 → w447486
def w706717 : Prop := v483322 → w615724 → w638648 → v156845 → w277303 → w638417 → w072489
def w289284 : Prop := v483322 → w638648 → w277303 → w072489 → w147839
def w885431 : Prop := v483322 → w638648 → v156845 → w447486 → v129817
def w671409 : Prop := v483322 → w638648 → v156845 → w253815
def w556550 : Prop := v483322 → w638648 → v156845 → w147839 → v129817 → w253815 → Span
def w589623 : Prop := v483322 → w638648 → v156845 → w693077 → v307400 → w168252
def w821645 : Prop := v483322 → w638648 → v156845 → w693077 → w638417 → w050331 → v751885
def w080403 : Prop := v483322 → w638648 → w199237 → Span → w168252 → v751885 → w839363
def w035547 : Prop := v483322 → w535915 → w638648 → w693077 → w204233
def w462209 : Prop := v483322 → w020313 → w638648 → w693077 → v033284
def w321132 : Prop := v483322 → w671344
def w826256 : Prop := v483322 → v516805 → w131992 → w204233 → w671344 → w224883
def w245073 : Prop := v483322 → w671344 → w816080
def w134866 : Prop := v388836
def w134783 : Prop := v483322 → w638417 → w671344 → w224883 → w357098
def w691696 : Prop := v483322 → w638648 → w839363 → v033284 → w224883 → w816080 → v388836 → w179186

end w439130.w893729.Loc
