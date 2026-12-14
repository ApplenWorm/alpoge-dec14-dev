import P.M26659
import P.M38740
set_option autoImplicit false

namespace w456828
open MvPolynomial

def w731930 : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ w731930 k x
def const (n : ℕ) : ℕ := w731930 (w731930 99 n) 1
def w986759 (N : ℕ) : ℕ := 2 ^ 2 ^ (21 * N + 200)

def w093412 : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : w985791.w201436 K N δ),
  ∃ (G : MvPolynomial (Fin (N + 1)) K) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
    e ≤ const (N + δ) * Module.finrank ℚ K ^ w986759 N ∧
    ∀ x, x ≠ 0 → (const (N + δ) * Module.finrank ℚ K ^ w986759 N : ℕ) * f.v599583 x ≤ 1 → eval x G = 0
def w557507 : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : w985791.w201436 K N δ),
  ∃ (G : MvPolynomial (Fin (N + 1)) K) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
    e ≤ const (N + δ) * Module.finrank ℚ K ^ w986759 N ∧ ∀ x, x ≠ 0 → f.v930451 x → eval x G = 0
def w191459 : Prop := ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : w985791.w201436 K 2 δ) (x : Fin 3 → K),
  x ≠ 0 → ¬ f.v930451 x → 1 ≤ (δ : ℝ) ^ (const δ * Module.finrank ℚ K ^ δ ^ 2 ^ 250) * f.v599583 x
def v595275 : Prop := ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : w901613.w201436 K δ)
  (T : Finset (Projectivization K (Fin 3 → K))), (∀ P ∈ T, f.w949109 P.rep) →
    T.card ≤ const δ * Module.finrank ℚ K ^ δ ^ 2 ^ 250
def v419420 : Prop := ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : w901613.w201436 K δ)
  (T : Finset (Projectivization K (Fin 3 → K))), (∀ P ∈ T, f.v930451 P.rep) →
    T.card ≤ δ ^ (const δ * Module.finrank ℚ K ^ δ ^ 2 ^ 250)
def w759970 : Prop := ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : w901613.w201436 K δ)
  (T : Finset (Projectivization K (Fin 3 → K))), (∀ P ∈ T, f.v930451 P.rep) →
    T.card ≤ w731930 (w731930 (250 * δ) 1) 1 * Module.finrank ℚ K ^ w731930 (250 * δ) 1

end w456828
