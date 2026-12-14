import P.M47063
import P.M83699

open scoped BigOperators
noncomputable section
namespace w439130.w906888
open w357961 w357961.w560388.w846893 MvPolynomial NumberField v896959 Module
open w357961.w560388.w574028 (ex)

abbrev w966525 (r : ℕ) : Type := Fin 10 ⊕ Fin (r ^ 2 + 1)

def w597723 {R : Type} [CommRing R] (r K : ℕ) (G : MvPolynomial (Fin 2) R) (s₀ n₀ M : R) :
    Fin 5 → MvPolynomial (w966525 r) R :=
  ![C (s₀ ^ r) * rename ![.inl 0, .inl 1] G - X (.inl 2) ^ r * X (.inl 3),
    C n₀ * rename ![.inl 0, .inl 1] G - (∏ j, X (.inr j) ^ ex r j) * X (.inl 6),
    X (.inl 4) * X (.inl 2) + X (.inl 5) * X (.inl 7) - C s₀,
    X (.inl 7) - X (.inl 0) ^ K * ∏ j, X (.inr j) ^ (ex r j - 1),
    X (.inl 8) * X (.inl 0) + X (.inl 9) * X (.inl 1) - C M]

def w051846 {R : Type} [CommRing R] (j : ℕ) (G : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  aeval ![X 0 - C (j : R) * X 1, X 1] G

structure w817248 {F : Type} [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (h N A o : ℝ)
    (z : w966525 r → 𝓞 F) (s₀ n₀ M : 𝓞 F) : Prop where
  rel : ∀ i, eval z (w597723 r K G s₀ n₀ M i) = 0
  lead : eval ![0, 1] G ≠ 0
  ne : s₀ ≠ 0 ∧ n₀ ≠ 0 ∧ M ≠ 0 ∧ z (.inl 0) ≠ 0 ∧ z (.inl 7) ≠ 0
  w373745 : r * w168457 s₀ ≤ o ∧ w168457 n₀ ≤ o ∧ w168457 M ≤ o ∧ ∀ i, w168457 (G.coeff i) ≤ o
  range : 0 ≤ A ∧ A ≤ q * h + o
  point : w168457 (z (.inl 0)) ≤ h + o ∧ w168457 (z (.inl 1)) ≤ h + o ∧ h - o ≤ w370835 (z (.inl 0))
  unit : r * w168457 (z (.inl 2)) ≤ q * h - A + o ∧ w168457 (z (.inl 3)) ≤ A + o
  w464261 : K * (h - o) + ((1 - 2 / r) * A - N - o) ≤ w370835 (z (.inl 7))
  all : ∀ l, w168457 (z l) ≤ (K + q + 1) * (h + o)

def w202772 (q r : ℕ) (F : Type) [Field F] [NumberField F] (H : ℝ) : ℝ :=
  100 * ((q : ℝ) + r) ^ 5 * (H + (1 + Real.log (finrank ℚ F) + w836812 F))

def w072961 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ) (a b : 𝓞 F), 2 ≤ r →
    G.IsHomogeneous q → 0 ≤ H → (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) → b ≠ 0 → eval ![a, b] G ≠ 0 →
    w202772 q r F H ≤ w351061.ht ((a : F) / b) →
    ∃ (j : ℕ) (A : ℝ) (z : w966525 r → 𝓞 F) (s₀ n₀ M : 𝓞 F),
      w817248 q r K (w051846 j G) (w351061.ht ((a : F) / b)) (w426654 q G a b) A (w202772 q r F H) z s₀ n₀ M

def w675147 (Φ : (ℕ → ℕ) → ℕ → ℕ → ℕ) : Prop := ∀ B : ℕ → ℕ, w984917 B → w785342 (Φ B)

theorem w275403 {Φ : (ℕ → ℕ) → ℕ → ℕ → ℕ} {B : ℕ → ℕ} (hB : w984917 B) (h₁ : w675147 Φ)
    (h₂ : w616639) (h₃ : w593466) : w151770 (fun n => Φ B 3 (n + 1)) ∧
      w213915 fun n => 9 * Φ B 3 (n + 1) * (Φ B 3 (n + 1)).factorial :=
  have h : w151770 fun n => Φ B 3 (n + 1) := fun n => h₂ n _ (h₁ B hB 3 (n + 1) le_rfl)
  ⟨h, w696168 h₃ h⟩

end w439130.w906888
