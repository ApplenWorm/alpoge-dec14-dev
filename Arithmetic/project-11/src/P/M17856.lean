import P.M31974
import P.M76491

section

open scoped BigOperators
noncomputable section
namespace w403962.w820376.w552837
open MvPolynomial NumberField

def w868657 {ι : Type} (q : ℕ) (x v : ι → ℚ) : Prop :=
  ∃ c : ℚ, 0 ≤ padicValRat q (q * c) ∧ ∀ l, 0 ≤ padicValRat q (v l / x l - c * padicValRat q (x l))

def w360535 {σ ι : Type} [Fintype σ] [DecidableEq σ] (x : ι → ℚ) (V : Matrix σ ι ℚ)
    (G : ℝ) : Prop :=
  ∃ (S : Finset Nat.Primes) (o : Nat.Primes → ℝ) (o' : ℝ), (∀ q ∉ S, o q = 0) ∧
    G ≤ ∑ q ∈ S, o q * Real.log (q : ℕ) + o' ∧ ∀ C : Matrix σ σ ℚ, C.det ≠ 0 →
      (∀ q : Nat.Primes, (∀ a, w868657 q x ((C * V) a)) → o q ≤ padicValRat q C.det) ∧
      ((∀ a l, |(C * V) a l / x l| ≤ 1) → o' ≤ -Real.log |(C.det : ℝ)|)

def v864413 {s r : ℕ} (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) ℤ) (x : Fin s ⊕ Fin r → ℚ)
    (V : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ) : Prop :=
  (∀ a b, V a (.inl b) = if a = b then 1 else 0) ∧ ∀ a i, ∑ l, aeval x (pderiv l (ρ i)) * V a l = 0

def w333998 (K k g κ m T : ℕ) : Prop :=
  ∀ (s r X : ℕ) (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) ℤ) (x : Fin s ⊕ Fin r → ℚ)
      (V : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ)
    (J : ℝ), 0 < s → 0 < r → s + r ≤ K → 2 ≤ X → (∀ i, w759676.v721114 X g (ρ i) ∧ aeval x (ρ i) =
        0) →
    aeval x (w820376.w057328.v882934 ρ) ≠ 0 → (∀ l, x l ≠ 0) → v864413 ρ x V →
        T * Real.log X ≤ J →
    ∑ l, Height.logHeight₁ (x l) ≤ K * J → w360535 x V (J / k) → w759676.w764877 κ m
        J fun i => x (.inl i)

def w289288 (K k L : ℕ) : ℕ := 10 ^ 12 * (K + 1) ^ 3 * k * (L + 1)

def w885023 : Prop := ∀ K k L m : ℕ, 0 < k → k ≤ 2 ^ L →
  w333998 K k (2 ^ 2 ^ L) (2 ^ 2 ^ w289288 K k L) m ((m + 2) ^ 2 ^ 2 ^ w289288 K k L)

def w419946 {σ ι : Type} [Fintype σ] {d : ℕ} (ξ : ι → MvPolynomial (Fin d) ℤ) (a : Fin d → ℚ)
    (v : Matrix σ (Fin d) ℚ) :
    Prop :=
  ∀ c : σ → ℚ, ∃ γ : Fin d → PowerSeries ℚ, (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧
    PowerSeries.coeff 1 (γ l) = ∑ b, c b * v b l) ∧ ∀ i, aeval a (ξ i) = 0 → aeval γ (ξ i) = 0

def w006416 (d : ℕ) : ℕ := (d + 3).factorial ^ 6

def v625783 : Prop := ∀ d : ℕ, ∃ (N : ℕ) (ξ : Fin N → MvPolynomial (Fin d) ℤ), N ≤ w006416 d ∧
  (∀ i, w759676.v721114 2 (w006416 d) (ξ i)) ∧ ∀ (F : Type) [Field F] [NumberField F] (x₀ : F) (s
      : ℕ)
    (v : Matrix (Fin s) (Fin d) ℚ), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 →
        LinearIndependent ℚ v.row →
    w419946 ξ (w759676.w913974 d x₀) v →
    w360535
        (fun i : {i // aeval (w759676.w913974 d x₀) (ξ i) ≠ 0} =>
            aeval (w759676.w913974 d x₀) (ξ i))
      (Matrix.of fun b i => ∑ l, aeval (w759676.w913974 d x₀) (pderiv l (ξ i)) * v b l)
      (s * (w351061.ht x₀ - w351061.w647290 x₀ - Real.log |(discr F : ℝ)| / d) - w006416 d)

end w403962.w820376.w552837
