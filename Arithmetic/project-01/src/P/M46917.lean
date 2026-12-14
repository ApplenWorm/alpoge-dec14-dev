import P.M51845
import P.M29904
import P.M91080
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w456828
open MvPolynomial Module Matrix E291425 w901613 w901613.L w901613.C w985791.w551207
open w985791 (w236753)
noncomputable section

def w151481 : Prop := ∀ N, 1 ≤ N → ∃ c : ℕ, c ≤ 2 ^ (N + 1) * (9 + 18 * N) + 329 * (N + 1) ^ 2 ∧
  ∀ (K : Type) [Field K] [NumberField K] (s : ℕ) (Φ : w901613.v838904 K N s) (X Y : Set (v954643 K N))
  (U : ℝ), 1 ≤ U → c * finrank ℚ K * U ≤ s → Φ.v006515 X Y → w135607 U X → w135607 U Y → ¬ v893965 (c * s ^ c) X
def w774193 (N : ℕ) : Prop := ∃ L k c : ℕ, L + k + c ≤ Q.T (185 + 20 * N) N ∧
  ∀ (K : Type) [Field K] [NumberField K] (W : ℕ) (U : ℝ) (e : ℕ → ℕ)
  (f : ∀ j, w901613.v838904 K N (e j)) (X : ℕ → Set (v954643 K N)), c * finrank ℚ K ^ c ≤ W → (W : ℝ) ^ k ≤ U →
  (∀ j < L, W ≤ e j ∧ e j ≤ W ^ 2 ∧ (f j).v006515 (X j) (X (j + 1))) → (∀ j ≤ L, w135607 U (X j)) →
  ∃ w385834 : (K →+* w687479) → (K →+* w687479) → Prop,
    (∀ K₁ : IntermediateField ℚ K, (∀ σ σ', w385834 σ σ' → ∀ a ∈ K₁, σ a = σ' a) →
      w360195 K₁ ≤ c * (finrank ℚ K : ℝ) ^ c * (U / W + (W : ℝ) ^ k)) ∧
    ∀ σ σ', w385834 σ σ' → ∃ γ : Fin (N + 1) → v514832 w687479 N, w450223 (W ^ k) γ ∧
      w932892 (W ^ k) (X 0) fun x => ∃ a : w687479, a ≠ 0 ∧ ∀ i, eval (σ ∘ x) (γ i) = a * σ' (x i)
def w392155 : Prop := ∀ N, ∃ c ≤ Q.T 20 N, ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : w901613.v838904 K N δ) (σ : K →+* w687479)
  (g : w463224 N) (ε : ℝ), g.d = δ → (∀ i, g.F i = map σ (f.F i)) → v033979 g → c * finrank ℚ K * ε ≤ 1 →
    ¬ v893965 (c * finrank ℚ K ^ c) (w236753 f ε)
def w480905 (N : ℕ) : Prop := ∀ η : ℝ, 0 < η → ∀ s : ℕ, 2 ≤ s → 100 * (N + 1) * 2 ^ N ≤ s * η → ∃ b ≤ w731930 (T 40 (N + s)) 1,
  ∀ (K : Type) [Field K] [NumberField K] (Φ : w901613.v838904 K N s)
  (X Y : Set (v954643 K N)) (U : ℝ), b * (finrank ℚ K : ℝ) * (1 + w360195 K) ≤ U → Φ.v006515 X Y → w135607 U X → w135607 U Y →
    ∃ u : GL (Fin (N + 1)) K, w932892 b X fun x => ht (u.1.mulVec x) ≤ η * U
def w711439 : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∃ c ≤ w731930 (T 80 (N + δ)) 1, ∃ κ ≤ Q.T (195 + 20 * N) N,
  ∀ (K : Type) [Field K] [NumberField K] (f : w901613.v838904 K N δ) (ε : ℝ),
  (c * finrank ℚ K ^ κ : ℕ) * ε ≤ 1 → ¬ v893965 (c * finrank ℚ K ^ κ) (w236753 f ε)
def w966731 : Prop := ∀ q, ∃ (lam : ℝ) (c κ : ℕ), c ≤ T 800 q ∧ κ ≤ Q.T 228 q ∧ κ ≤ c ∧ 2 ≤ lam ^ κ ∧ 1 < lam ∧
  ∀ (K : Type) [Field K] [NumberField K] (T : ℕ)
  (C : v887503 K q (c * finrank ℚ K ^ κ) T) (H₀ : ℝ), 1 ≤ H₀ → (∀ ν ≤ T, w135607 H₀ (C.Y ν)) →
    ∃ (H : ℝ) (u : ℕ → GL (Fin 2) K), 1 ≤ H ∧ H * lam ^ T ≤ c * (finrank ℚ K : ℝ) ^ κ * H₀ ∧
      ∀ ν ≤ T, ∀ x ∈ C.Y ν, ht ((u ν).1.mulVec x) ≤ lam ^ ν * H
def w911194 : Prop := ∀ δ, 2 ≤ δ → ∃ q c : ℕ, q + c ≤ Q.T 4 δ ∧ ∀ (K : Type) [Field K] [NumberField K] (f : w901613.w201436 K δ) (D n : ℕ)
  (S : Finset (Projectivization K (Fin 3 → K))), ¬ v893965 D {x : v954643 K 2 | x ≠ 0 ∧ f.v930451 x} → (∀ P ∈ S, f.w949109 P.rep) →
  c * (D + n + 1) ^ c < S.card → ∃ H₀ : ℝ, ∀ T, ∃ C : v887503 K q n T, ∀ ν ≤ T, w135607 H₀ (C.Y ν)
def w322443 : Prop := ∀ δ (δ0 : 0 < δ), ∃ c ≤ Q.T 2 δ, ∀ (K : Type) [Field K] [NumberField K] (f : w901613.w201436 K δ) (D : ℕ) (x : v954643 K 2),
  x ≠ 0 → ¬ f.v930451 x → ¬ v893965 D {y | ∃ j ≤ c * D ^ c, y = f.v089970^[j] x} → Nonempty (w674267 f δ0 D (c * D ^ c) x)
def w254625 : Prop := ∀ δ, 2 ≤ δ → ∃ c ≤ T 850 δ, ∃ κ ≤ Q.T 230 δ,
  ∀ (K : Type) [Field K] [NumberField K] (σ : Type) [Finite σ] (w733626 : σ → σ) (e m : σ → ℕ)
  (ψ : ∀ s, w901613.v838904 K 1 (e s)) (D : ℕ) (ε : ℝ), (∃ s₀, ∀ s, ∃ j ≤ D, w733626^[j] s₀ = s) →
  (∀ s, 0 < m s ∧ m s ≤ D ∧ e s ≤ δ ^ 2 ∧ e s * m (w733626 s) = δ * m s) →
  (∀ s, v893965 (c * finrank ℚ K ^ κ) (w375444 (w411932 w733626 ψ) δ s ε)) → 1 ≤ (δ : ℝ) ^ (c * (finrank ℚ K * D)) * ε
def w430536 : Prop := ∀ δ (δ0 : 0 < δ), 2 ≤ δ → ∃ c ≤ T 880 δ, ∃ κ ≤ Q.T 231 δ,
  ∀ (K : Type) [Field K] [NumberField K] (f : w901613.w201436 K δ) (D a : ℕ)
  (x : v954643 K 2) (ε : ℝ) (Z : w674267 f δ0 D a x), ¬ f.v930451 x → x ∈ w236753 f.v207258 ε → (∀ s, ¬ w105562 (Z.C s)) →
    1 ≤ (δ : ℝ) ^ (a + c * (finrank ℚ K * D) ^ κ) * ε
def w827445 : Prop := ∃ c ≤ w731930 (T 81 5) 1, ∃ κ ≤ Q.T 216 1,
  ∀ δ (δ0 : 0 < δ), 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : w901613.w201436 K δ) (P : w300491 (w702044 K) 2)
  (O : w877358 (w702044 K) P.Φ) (z : P.Φ) (x : v954643 K 2) (ε : ℝ), Over (w199037 f δ0) P P → w673381 P → w105562 P → v050344 P O → v405338 P O z →
    O.w615998 P.y (up x) → ¬ f.v930451 x → x ∈ w236753 f.v207258 ε → 1 ≤ (δ : ℝ) ^ (c * (finrank ℚ K * P.e) ^ κ) * ε
def w284919 : Prop := ∀ δ b, 2 ≤ δ → ∃ c ≤ T 58 (δ + b), ∀ (K : Type) [Field K] [NumberField K] (f : w901613.w201436 K δ) (σ : K →+* w687479)
  (D n J : ℕ) (S : Finset (Projectivization K (Fin 3 → K))), ¬ v893965 D {x : v954643 K 2 | x ≠ 0 ∧ f.v930451 x} → (∀ P ∈ S, f.v930451 P.rep) →
  c * ((finrank ℚ K + D + n) * δ ^ J) ^ 65536 < S.card →
    (∃ H₀ : ℝ, ∀ T, ∃ C : v887503 K (δ ^ 2) n T, ∀ ν ≤ T, w135607 H₀ (C.Y ν)) ∨ Nonempty (w572913 f σ b D n J)
def w381074 : Prop := ∃ c ≤ T 60 0, ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* w687479) (m : ℕ) (C : w478944 σ m) (X : Set (v954643 K 1))
  (g : GL (Fin 3) w687479) (U : ℝ), 1 ≤ U → v893965 (c * m ^ c) X → (∀ t ∈ X, w955610.v818239 (g.1 *ᵥ C.v749107 (σ ∘ t)) ≤ U) →
    ∃ u : GL (Fin 2) K, ∀ t ∈ X, ht (u.1 *ᵥ t) ≤ c * ((finrank ℚ K : ℝ) * m) ^ c * U

def w838592 : Prop := w151481 → (∀ N, w774193 N) → w392155 → (∀ N, 1 ≤ N → w480905 N) → w711439
def w023035 : Prop := w711439 → w093412 ∧ w557507
def w317032 : Prop := w151481 → w774193 1 → w966731
def w233946 : Prop := w711439 → w966731 → w191459
def w380108 : Prop := w711439 → w911194 → w966731 → v595275
def w341087 : Prop := w711439 → w284919 → w966731 → v419420

end
end w456828
