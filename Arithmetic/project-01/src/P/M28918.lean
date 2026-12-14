import P.M94429
import P.M36300
import P.M71505
import P.M71933
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w985791.w524132
open MvPolynomial Module w955610 w901613
noncomputable section
variable {L : Type} [Field L] (O : ValuationSubring L) {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

theorem w455492 (A : Matrix ι ι L) (n : ι → O.ValueGroup) (h : ∀ i j, O.valuation (A i j) ≤ n j) :
    O.valuation A.det ≤ ∏ j, n j := w901613.w524132.w455492 O A n h
theorem w451419 (A : Matrix ι ι L) (hA : ∀ i j, A i j ∈ O) (S : Submodule L (ι → L)) (t : O.ValueGroup)
    (h : ∀ c ∈ S, (∀ i, c i ∈ O) → ∀ j, O.valuation (Matrix.vecMul c A j) ≤ t) : O.valuation A.det ≤ t ^ finrank L S :=
  w901613.w524132.w451419 O A hA S t h
theorem w779582 (A : Matrix ι ι L) (hA : ∀ i j, A i j ∈ O) (C : Matrix ι' ι L) (B : Matrix ι ι' L) (t : O.ValueGroup)
    (n : ι' → O.ValueGroup) (h : ∀ i j, O.valuation ((C * A) i j) ≤ t) (hB : ∀ j i, O.valuation (B j i) ≤ n i) :
    O.valuation (C * B).det * O.valuation A.det ≤ t ^ Fintype.card ι' * ∏ i, n i := w901613.w524132.w779582 O A hA C B t n h hB
theorem w833841 [CharZero L] (χ : Matrix ι ι L →* L) (M : Matrix ι ι L) (h : M.det ≠ 0) :
    χ M ^ Fintype.card ι = χ (M.det • (1 : Matrix ι ι L)) := w901613.w524132.w833841 χ M h
theorem w225766 [CharZero L] (hO : ∀ q : ℚ, (q : L) ∈ O) (y : ι' → ι → L) :
    ∃ c : ι → ℕ, ∀ i, O.valuation (∑ a, c a * y i a) = w874281 O (y i) := w901613.w524132.w225766 O hO y

variable {N : ℕ}
theorem w538285 {n m : ℕ} (g : Fin n → v514832 L N) (hg : LinearIndependent L g) (hm : ∀ a, (g a).IsHomogeneous m)
    (E : Fin n → Subfield L) (z : Fin n → v954643 L N) (hc : ∀ i a α, (g a).coeff α ∈ E i) (hz : ∀ i j, j < i → ∀ a, z j a ∈ E i)
    (h : ∀ i, w712033 (E i) (z i)) : (Matrix.of fun a i => eval (z i) (g a)).det ≠ 0 :=
  w441089.w538285 g hg hm E z hc hz h
theorem w542278 (k : ℕ) : Fintype.card (w611616 N k) = (k + N).choose N :=
  w441089.w542278 k
theorem w331108 {k k' : ℕ} (h : k ≤ k') : Fintype.card (w611616 N k) ≤ Fintype.card (w611616 N k') :=
  w441089.w331108 h
theorem w853829 (n b : ℕ) : Fintype.card (w611616 N (8 * n + b)) ≤ 2 ^ N * Fintype.card (w611616 N (4 * n + b)) :=
  w441089.w853829 n b
theorem w447792 (hN : 1 ≤ N) {n b : ℕ} (hb : b + 2 ≤ n) :
    4 * Fintype.card (w611616 N (2 * n + b)) ≤ 3 * Fintype.card (w611616 N (4 * n + b)) :=
  w441089.w447792 hN hb
theorem w312055 (k : ℕ) : ∃ μ : Basis (w611616 N k) L (homogeneousSubmodule (Fin (N + 1)) L k),
    ∀ α, (μ α : v514832 L N) = X 0 ^ (k - α.1.degree) * ∏ i : Fin N, X i.succ ^ α.1 i :=
  w441089.w312055 k
theorem w372156 {s b₀ : ℕ} (Φ : Fin (N + 1) → v514832 L N) (hΦ : ∀ i, (Φ i).IsHomogeneous s)
    (A : Fin (N + 1) → Fin (N + 1) → v514832 L N) (h : ∀ j, X j ^ b₀ = ∑ i, A j i * Φ i) (a k : ℕ)
    (hk : k = a * s + (N + 1) * b₀) :
    ∃ g : Basis (w611616 N k) L (homogeneousSubmodule (Fin (N + 1)) L k), ∀ α, w154657 Φ a ((N + 1) * b₀) (g α) :=
  w441089.w372156 Φ hΦ A h a k hk

end
end w985791.w524132
