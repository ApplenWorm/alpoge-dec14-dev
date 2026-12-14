import P.M38740
import P.M44092
import P.M17326
set_option autoImplicit false

namespace w985791
open MvPolynomial Module E291425 w901613 w901613.L
noncomputable section

def w236753 {K : Type} [Field K] [NumberField K] {N e : ℕ} (f : w901613.v838904 K N e) (ε : ℝ) : Set (v954643 K N) :=
  {x | x ≠ 0 ∧ ∃ C : ℝ, ∀ n, ht (f.v089970^[n] x) ≤ ε * (e : ℝ) ^ n + C}
def w886509 : Prop := ∀ N (f : w463224 N) (q : P N), 2 ≤ f.d → Prime q → w042895 q → v050344 f q → q.IsHomogeneous 1
def w207974 : Prop := ∀ N (f f' : w463224 N) (G H : Fin (N + 1) → P N) (l M : P N) (e e' s : ℕ) (a c : w687479), s < f.d →
  s + 1 = e * e' → a ≠ 0 → c ≠ 0 → Prime l → l.IsHomogeneous 1 → v050344 f l → M.IsHomogeneous s →
  (∀ i, (G i).IsHomogeneous e ∧ (H i).IsHomogeneous e') → Function.Injective (bind₁ G) → (∃ i, ¬ l ∣ G i) →
  (∀ i, bind₁ G (H i) = C a * l ^ s * X i) → bind₁ G M = (C a * l ^ s) ^ e → (∀ i, bind₁ G (f'.F i) = C c * f.pull (G i)) → e = 1
def w811879 : Prop := ∀ N (f f' : w463224 N) (k : ℕ) (γ : Fin (N + 1) → P N), 1 ≤ N → 2 ≤ f.d → f'.d = f.d → w450223 k γ →
  (∀ i j, f.pull (γ i) * bind₁ γ (f'.F j) = f.pull (γ j) * bind₁ γ (f'.F i)) → w900565 γ ∨ v033979 f
def w170018 : Prop := w886509 → w207974 → w811879
def w838171 : Prop := ∀ N, ∃ c : ℕ, ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : w901613.v838904 K N δ) (σ : K →+* w687479)
  (g : w463224 N) (ε : ℝ), g.d = δ → (∀ i, g.F i = map σ (f.F i)) → v033979 g → c * finrank ℚ K * ε ≤ 1 →
    ¬ v893965 (c * finrank ℚ K ^ c) (w236753 f ε)
def w439448 : Prop := w886509 → w445754 → w838171
def w710439 (N : ℕ) : Prop := ∀ η : ℝ, 0 < η → ∃ s₀, ∀ s ≥ s₀, ∃ b : ℕ, ∀ (K : Type) [Field K] [NumberField K] (Φ : w901613.v838904 K N s)
  (X Y : Set (v954643 K N)) (U : ℝ), b * (finrank ℚ K : ℝ) ^ b * (1 + w360195 K) ≤ U → Φ.v006515 X Y → w135607 U X → w135607 U Y →
    ∃ u : GL (Fin (N + 1)) K, w932892 b X fun x => ht (u.1.mulVec x) ≤ η * U
def w995760 : Prop := w262917 → ∀ N, 1 ≤ N → w710439 N
def w424917 : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : w901613.v838904 K N δ) (ε : ℝ),
  (c * finrank ℚ K ^ κ : ℕ) * ε ≤ 1 → ¬ v893965 (c * finrank ℚ K ^ κ) (w236753 f ε)
def w238603 : Prop := w445754 → (∀ N, w370804 N) → w811879 → w838171 → (∀ N, 1 ≤ N → w710439 N) → w424917
def w599279 : Prop := w424917 → w093412 ∧ w557507

end
end w985791
