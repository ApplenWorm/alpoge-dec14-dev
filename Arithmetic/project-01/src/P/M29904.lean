import P.M01022
import P.M55849
import P.M65379
set_option autoImplicit false

namespace w985791.w551207
open MvPolynomial Module E291425 w901613 w901613.C
noncomputable section
variable {K : Type} [Field K] [NumberField K] {δ : ℕ}

structure w674267 (f : w901613.w201436 K δ) (δ0 : 0 < δ) (D a : ℕ) (x : v954643 K 2) : Type 1 where
  σ : Type
  [fin : Finite σ]
  C : σ → w300491 (w702044 K) 2
  w733626 : σ → σ
  o : ∀ s, Over (w199037 f δ0) (C s) (C (w733626 s))
  w443008 : ∃ l, 0 < l ∧ l ≤ D ∧ ∀ s, w733626^[l] s = s
  all : ∃ s₀, ∀ s, ∃ j ≤ D, w733626^[j] s₀ = s
  le : ∀ s, (C s).e ≤ D
  w309973 : ∀ s, w673381 (C s)
  co : ∀ s, ∃ O z, v050344 (C s) O ∧ v405338 (C s) O z ∧ ∃ j ≤ a, O.w615998 (C s).y (up (f.v089970^[j] x))
def w943397 : Prop := ∀ δ (δ0 : 0 < δ), ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : w901613.w201436 K δ) (D : ℕ) (x : v954643 K 2),
  x ≠ 0 → ¬ f.v930451 x → ¬ v893965 D {y | ∃ j ≤ c * D ^ c, y = f.v089970^[j] x} → Nonempty (w674267 f δ0 D (c * D ^ c) x)
def w411932 {σ : Type} (w733626 : σ → σ) {e : σ → ℕ} (ψ : ∀ s, w901613.v838904 K 1 (e s)) (z : σ × v954643 K 1) : σ × v954643 K 1 :=
  (w733626 z.1, (ψ z.1).v089970 z.2)
def w375444 {σ : Type} (T : σ × v954643 K 1 → σ × v954643 K 1) (δ : ℕ) (s : σ) (ε : ℝ) : Set (v954643 K 1) :=
  {t | t ≠ 0 ∧ ∃ C : ℝ, ∀ n, ht (T^[n] (s, t)).2 ≤ ε * (δ : ℝ) ^ n + C}
def w926943 : Prop := ∀ δ, 2 ≤ δ → ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (σ : Type) [Finite σ] (w733626 : σ → σ) (e m : σ → ℕ)
  (ψ : ∀ s, w901613.v838904 K 1 (e s)) (D : ℕ) (ε : ℝ), (∃ s₀, ∀ s, ∃ j ≤ D, w733626^[j] s₀ = s) →
  (∀ s, 0 < m s ∧ m s ≤ D ∧ e s ≤ δ ^ 2 ∧ e s * m (w733626 s) = δ * m s) →
  (∀ s, v893965 (c * finrank ℚ K ^ c) (w375444 (w411932 w733626 ψ) δ s ε)) → 1 ≤ (δ : ℝ) ^ (c * (finrank ℚ K * D)) * ε
def w940053 : Prop := w131804 → w926943
def w275580 : Prop := ∀ δ (δ0 : 0 < δ), 2 ≤ δ → ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : w901613.w201436 K δ) (D a : ℕ)
  (x : v954643 K 2) (ε : ℝ) (Z : w674267 f δ0 D a x), ¬ f.v930451 x → x ∈ w236753 f.v207258 ε → (∀ s, ¬ w105562 (Z.C s)) →
    1 ≤ (δ : ℝ) ^ (a + c * (finrank ℚ K * D) ^ c) * ε
def w198690 : Prop := w926943 → w275580
def w538196 : Prop := ∃ c : ℕ, ∀ δ (δ0 : 0 < δ), 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : w901613.w201436 K δ) (P : w300491 (w702044 K) 2)
  (O : w877358 (w702044 K) P.Φ) (z : P.Φ) (x : v954643 K 2) (ε : ℝ), Over (w199037 f δ0) P P → w673381 P → w105562 P → v050344 P O → v405338 P O z →
    O.w615998 P.y (up x) → ¬ f.v930451 x → x ∈ w236753 f.v207258 ε → 1 ≤ (δ : ℝ) ^ (c * (finrank ℚ K * P.e) ^ c) * ε
def w231710 : Prop := ∀ (K : Type) [Field K] [NumberField K] (P : w300491 (w702044 K) 2) (O : w877358 (w702044 K) P.Φ) (z : P.Φ), w799124 O z →
  O.v121985 z = -2 → ∃ (T : Set (w877358 (w702044 K) P.Φ)) (C : ℝ), T.Finite ∧ ∀ v ∉ T, ∀ (p : v954643 K 2) (c : K), v.w615998 P.y (up p) →
    Val P z v c → ht (![c, 1] : v954643 K 1) ≤ (2 * P.e + 4) * ht p + C
def w686478 : Prop := ∀ (K : Type) [Field K] [NumberField K] (p q r : K), ∃ C : ℝ, ∀ a b c : K, a ^ 3 + p * a ^ 2 + q * a + r ≠ 0 →
  (c - a) ^ 2 * (b - a) ^ 2 - 2 * (c - a) * (2 * (a ^ 3 + p * a ^ 2 + q * a + r) + (3 * a ^ 2 + 2 * p * a + q) * (b - a)) +
    (3 * a ^ 2 + 2 * p * a + q) ^ 2 - 4 * (a ^ 3 + p * a ^ 2 + q * a + r) * (b + p + 2 * a) = 0 →
  ht (![c, 1] : v954643 K 1) ≤ 40 * (ht (![a, 1] : v954643 K 1) + ht (![b, 1] : v954643 K 1)) + C
def w376256 : Prop := w424917 → w231710 → w686478 → w538196
def w181154 : Prop := w424917 → w943397 → w275580 → w538196 → w191459

end
end w985791.w551207
