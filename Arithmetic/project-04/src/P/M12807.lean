import P.M26659
import P.M43400
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w901613
open MvPolynomial Module E291425
noncomputable section

abbrev v954643 (K : Type) (N : ℕ) : Type := Fin (N + 1) → K
abbrev v514832 (K : Type) [Field K] (N : ℕ) : Type := MvPolynomial (Fin (N + 1)) K

structure v838904 (K : Type) [Field K] (N e : ℕ) where
  F : Fin (N + 1) → v514832 K N
  hom : ∀ i, (F i).IsHomogeneous e
  w458269 : ∀ x : v954643 (AlgebraicClosure K) N, (∀ i, aeval x (F i) = 0) → x = 0

variable {K : Type} [Field K] {N e : ℕ}
def v838904.v089970 (f : v838904 K N e) (x : v954643 K N) : v954643 K N := fun i => eval x (f.F i)
def w201436.v207258 {δ : ℕ} (f : w201436 K δ) : v838904 K 2 δ := ⟨f.F, f.hom, f.w458269⟩
def v838904.v006515 (f : v838904 K N e) (X Y : Set (v954643 K N)) : Prop := ∀ x ∈ X, ∃ c : K, c ≠ 0 ∧ c • f.v089970 x ∈ Y
def w932892 (k : ℕ) (X : Set (v954643 K N)) (p : v954643 K N → Prop) : Prop :=
  ∃ (G : v514832 K N) (m : ℕ), G ≠ 0 ∧ G.IsHomogeneous m ∧ m ≤ k ∧ ∀ x ∈ X, eval x G ≠ 0 → p x
def v893965 (k : ℕ) (X : Set (v954643 K N)) : Prop := ¬ w932892 k X fun _ => False
def ht [NumberField K] (x : v954643 K N) : ℝ := Height.logHeight x / finrank ℚ K
def w135607 [NumberField K] (U : ℝ) (X : Set (v954643 K N)) : Prop := ∀ x ∈ X, x ≠ 0 ∧ ht x ≤ U
def w450223 (k : ℕ) (γ : Fin (N + 1) → v514832 K N) : Prop := ∃ (m m' : ℕ) (γ' : Fin (N + 1) → v514832 K N) (M : v514832 K N), m ≤ k ∧
  (∀ i, (γ i).IsHomogeneous m) ∧ (∀ i, (γ' i).IsHomogeneous m') ∧ M ≠ 0 ∧ ∀ i, bind₁ γ (γ' i) = M * X i
def w900565 (γ : Fin (N + 1) → v514832 K N) : Prop :=
  ∃ (A : GL (Fin (N + 1)) K) (h : v514832 K N), ∀ i, γ i = h * ∑ j, C (A.1 i j) * X j
def w360195 (K : Type) [Field K] [NumberField K] : ℝ := Real.log |(NumberField.discr K : ℝ)|

def w445754 : Prop := ∀ N, 1 ≤ N → ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (s : ℕ) (Φ : v838904 K N s) (X Y : Set (v954643 K N))
  (U : ℝ), 1 ≤ U → c * finrank ℚ K * U ≤ s → Φ.v006515 X Y → w135607 U X → w135607 U Y → ¬ v893965 (c * s ^ c) X
def w370804 (N : ℕ) : Prop := ∃ L k c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (W : ℕ) (U : ℝ) (e : ℕ → ℕ)
  (f : ∀ j, v838904 K N (e j)) (X : ℕ → Set (v954643 K N)), c * finrank ℚ K ^ c ≤ W → (W : ℝ) ^ k ≤ U →
  (∀ j < L, W ≤ e j ∧ e j ≤ W ^ 2 ∧ (f j).v006515 (X j) (X (j + 1))) → (∀ j ≤ L, w135607 U (X j)) →
  ∃ w385834 : (K →+* w687479) → (K →+* w687479) → Prop,
    (∀ K₁ : IntermediateField ℚ K, (∀ σ σ', w385834 σ σ' → ∀ a ∈ K₁, σ a = σ' a) →
      w360195 K₁ ≤ c * (finrank ℚ K : ℝ) ^ c * (U / W + (W : ℝ) ^ k)) ∧
    ∀ σ σ', w385834 σ σ' → ∃ γ : Fin (N + 1) → v514832 w687479 N, w450223 (W ^ k) γ ∧
      w932892 (W ^ k) (X 0) fun x => ∃ a : w687479, a ≠ 0 ∧ ∀ i, eval (σ ∘ x) (γ i) = a * σ' (x i)
def w866352 : Prop := ∀ (k : ℕ) (γ : Fin 2 → v514832 w687479 1), w450223 k γ → w900565 γ
def w013658 : Prop := ∀ δ, 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : w201436 K δ),
  ¬ v893965 (c * finrank ℚ K ^ κ) {x : v954643 K 2 | x ≠ 0 ∧ f.v930451 x} ∨ ∀ (σ σ' : K →+* w687479) (k : ℕ) (γ : Fin 3 → v514832 w687479 2), w450223 k γ →
    (∀ i j, bind₁ (fun l => map σ (f.F l)) (γ i) * bind₁ γ (map σ' (f.F j)) =
      bind₁ (fun l => map σ (f.F l)) (γ j) * bind₁ γ (map σ' (f.F i))) → w900565 γ
def w710439 : Prop := ∀ η : ℝ, 0 < η → ∃ s₀, ∀ s ≥ s₀, ∃ b : ℕ, ∀ (K : Type) [Field K] [NumberField K] (Φ : v838904 K 2 s)
  (X Y : Set (v954643 K 2)) (U : ℝ), b * (finrank ℚ K : ℝ) ^ b * (1 + w360195 K) ≤ U → Φ.v006515 X Y → w135607 U X → w135607 U Y →
    ∃ u : GL (Fin 3) K, w932892 b X fun x => ht (u.1.mulVec x) ≤ η * U
structure v887503 (K : Type) [Field K] (q n T : ℕ) where
  e : ℕ → ℕ
  ψ : ∀ ν, v838904 K 1 (e ν)
  Y : ℕ → Set (v954643 K 1)
  deg : ∀ ν < T, 2 ≤ e ν ∧ e ν ≤ q
  maps : ∀ ν < T, (ψ ν).v006515 (Y ν) (Y (ν + 1))
  gen : ∀ ν ≤ T, v893965 n (Y ν)
def w131804 : Prop := ∀ q, ∃ (lam : ℝ) (c : ℕ), 1 < lam ∧ ∀ (K : Type) [Field K] [NumberField K] (T : ℕ)
  (C : v887503 K q (c * finrank ℚ K ^ c) T) (H₀ : ℝ), 1 ≤ H₀ → (∀ ν ≤ T, w135607 H₀ (C.Y ν)) →
    ∃ (H : ℝ) (u : ℕ → GL (Fin 2) K), 1 ≤ H ∧ H * lam ^ T ≤ c * (finrank ℚ K : ℝ) ^ c * H₀ ∧
      ∀ ν ≤ T, ∀ x ∈ C.Y ν, ht ((u ν).1.mulVec x) ≤ lam ^ ν * H
def w950789 : Prop := ∀ δ, 2 ≤ δ → ∃ q c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : w201436 K δ) (D n : ℕ)
  (S : Finset (Projectivization K (Fin 3 → K))), ¬ v893965 D {x : v954643 K 2 | x ≠ 0 ∧ f.v930451 x} → (∀ P ∈ S, f.w949109 P.rep) →
  c * (D + n + 1) ^ c < S.card → ∃ H₀ : ℝ, ∀ T, ∃ C : v887503 K q n T, ∀ ν ≤ T, w135607 H₀ (C.Y ν)

def w729678 : Prop := w445754 → w370804 2 → w013658 → w710439 → w721538
def w101062 : Prop := w721538 → w950789 → w131804 → v595275

end
end w901613
