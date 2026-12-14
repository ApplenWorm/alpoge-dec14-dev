import P.M35703
import P.M71087

namespace w439130.w886199
def w527032 (q n : ℕ) : ℕ := (2 * n + 4) ^ 4 ^ (q + 1)
def w242830 (n : ℕ) : ℕ := w527032 (2 * n + 1) (6 * n + 6) ^ 4
end w439130.w886199

noncomputable section
namespace w439130.w886199
open NumberField Height MvPolynomial Module v861911

def w956792 {F ι τ : Type} [Field F] [Fintype τ] {Λ : Set τ} (s : v329938 F Λ) (ρ : ι → MvPolynomial τ F) : Prop :=
  ∀ x y : τ → AlgebraicClosure F, x ≠ 0 → (∀ l ∈ Λ, x l ≠ 0) → (∀ i, aeval x (ρ i) = 0) → v864413 ρ x y →
    (∀ a b c, x c ^ (s.W + s.k) * s.v080867 a b x y = x b ^ (s.W + s.k) * s.v080867 a c x y) ∧
      ∀ a b (t : AlgebraicClosure F), s.v080867 a b x (y + t • x) = s.v080867 a b x y

def v475981 (w045661 : Prop) (𝒟 : Set ℕ) (A : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (ι τ F : Type) [Fintype ι] [Fintype τ] [Field F] [NumberField F] (Λ : Set τ) (ρ : ι → MvPolynomial τ F)
    (s : v329938 F Λ) (z : τ → F), finrank ℚ F ∈ 𝒟 → w045661 ∨ Λ = ∅ → Fintype.card ι ≤ n → Fintype.card τ ≤ n →
    (∀ i, ∃ δ ≤ n, (ρ i).IsHomogeneous δ) → s.m ≤ n → s.W ≤ n → s.k ≤ n → w956792 s ρ →
    (∀ l ∈ Λ, z l ≠ 0) → (∀ i, eval z (ρ i) = 0) → s.w895947 ρ z →
      (s.k / s.m - 1 / (n + 1) : ℝ) * logHeight z ≤ w743146 (fun _ => ()) Λ z +
        A n * (w913095 ρ + finrank ℚ F) + B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)

def v419420 : Prop := ∃ A C, v475981 True Set.univ A C C
def w564828 : Prop := ∀ d, ∃ A C, v475981 True {d} A (fun _ _ => 1) C
def w374723 : Prop := ∃ A C, Computable A ∧ Computable₂ C ∧ v475981 False Set.univ A C C
def w906888 : Prop := ∃ (A B : ℕ → ℕ) (C : ℕ → ℕ → ℕ), v475981 True Set.univ A (fun n _ => B n) C

def w530654 : Prop := ∀ (q n : ℕ) (ι F : Type) [Fintype ι] [Field F] [NumberField F]
  (f P : MvPolynomial (Fin (q + 1)) F) (ρ : ι → MvPolynomial (Fin (q + 1)) F) (H : ℝ),
  Fintype.card ι ≤ (n + 1) ^ (q + 1) → (finSuccEquiv F q f).Monic → f.totalDegree = (finSuccEquiv F q f).natDegree →
    f.totalDegree ≤ n → P.totalDegree ≤ n → (∀ i, (ρ i).totalDegree ≤ n) → (∀ α, w351061.ht (f.coeff α) ≤ H) →
    (∀ i α, w351061.ht ((ρ i).coeff α) ≤ H) →
    (∃ x : Fin (q + 1) → AlgebraicClosure F, aeval x f = 0 ∧ (∀ i, aeval x (ρ i) = 0) ∧ aeval x P ≠ 0) →
    ∃ (ρ' : Set (MvPolynomial (Fin q) F)) (P' : MvPolynomial (Fin q) F), P'.totalDegree ≤ 2 * n ^ 2 ∧
      (∀ g ∈ ρ', g.totalDegree ≤ 2 * n ^ 2 ∧ ∀ α, w351061.ht (g.coeff α) ≤ (n + 2) ^ (2 * q + 8) * (H + 1)) ∧
      (∃ x : Fin q → AlgebraicClosure F, (∀ g ∈ ρ', aeval x g = 0) ∧ aeval x P' ≠ 0) ∧
      ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra F L] (x : Fin q → L), (∀ g ∈ ρ', aeval x g = 0) → aeval x P' ≠ 0 →
        ∃ ξ : L, aeval (Fin.cons ξ x : Fin (q + 1) → L) f = 0 ∧ (∀ i, aeval (Fin.cons ξ x : Fin (q + 1) → L) (ρ i) = 0) ∧
          aeval (Fin.cons ξ x : Fin (q + 1) → L) P ≠ 0

def w160252 : Prop := ∀ (q n : ℕ) (F : Type) [Field F] [NumberField F] (ρ : Set (MvPolynomial (Fin q) F))
  (P : MvPolynomial (Fin q) F) (H : ℝ), 0 ≤ H → P.totalDegree ≤ n →
    (∀ g ∈ ρ, g.totalDegree ≤ n ∧ ∀ α, w351061.ht (g.coeff α) ≤ H) →
    (∃ x : Fin q → AlgebraicClosure F, (∀ g ∈ ρ, aeval x g = 0) ∧ aeval x P ≠ 0) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (x : Fin q → L), finrank F L ≤ w527032 q n ∧
      IntermediateField.adjoin F (Set.range x) = ⊤ ∧ (∀ i, w351061.ht (x i) ≤ w527032 q n * (H + 1)) ∧
      (∀ g ∈ ρ, aeval x g = 0) ∧ aeval x P ≠ 0
def w304920 : Prop := w530654 → w160252

def w755085 : Prop := ∀ (q n : ℕ) (F : Type) [Field F] [NumberField F] (ρ : Set (MvPolynomial (Fin q) F))
  (P : MvPolynomial (Fin q) F) (H : ℝ), 0 ≤ H → P.totalDegree ≤ n →
    (∀ g ∈ ρ, g.totalDegree ≤ n ∧ ∀ α, w351061.ht (g.coeff α) ≤ H) →
    (∃ x : Fin q → AlgebraicClosure F, (∀ g ∈ ρ, aeval x g = 0) ∧ aeval x P ≠ 0) →
    ∃ φ : MvPolynomial (Fin q) F →ₗ[F] F, φ P ≠ 0 ∧
      (∀ α : Fin q →₀ ℕ, α.degree ≤ n → w351061.ht (φ (monomial α 1)) ≤ (q + n + 1) * w527032 q n ^ 3 * (H + 1)) ∧
      ∀ Q, (∀ x : Fin q → AlgebraicClosure F, (∀ g ∈ ρ, aeval x g = 0) → aeval x Q = 0) → φ Q = 0
def w753099 : Prop := w160252 → w755085

def w800541 : Prop := ∀ (n : ℕ) (ι τ F : Type) [Fintype ι] [Fintype τ] [Field F] [NumberField F] (Λ : Set τ)
  (ρ : ι → MvPolynomial τ F) (s : v329938 F Λ), Fintype.card τ ≤ n → (∀ i, (ρ i).totalDegree ≤ n) →
    s.m ≤ n → s.W ≤ n → s.k ≤ n → w956792 s ρ → ∃ s' : v329938 F Λ, s'.m = s.m ∧ s'.W = s.W ∧ s'.k = s.k ∧
      w956792 s' ρ ∧ w913095 s'.σ ≤ w242830 n * (w913095 ρ + finrank ℚ F) ∧
      ∀ a, ∃ c : Fin s'.N → F, ∀ b, s.σ (a, b) = ∑ a', c a' • s'.σ (a', b)
def w144710 : Prop := w755085 → w800541

def w904209 : Prop := w800541 → ∀ w045661 𝒟 A B C, w769028 w045661 𝒟 A B C →
  v475981 w045661 𝒟 (fun n => A n * (w242830 n + 1)) B C

end w439130.w886199
