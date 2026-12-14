import P.M33025
import P.M59243
import P.M89957

set_option autoImplicit false
noncomputable section
namespace w258468.P
open MvPolynomial IntermediateField Set GT Module
open w803620 (w558847 w988133 w387038 v021549 w161820 w141995 w392597 Box w194778 v775441 v810589 ht v857391)
open w341306.w618655 (w686899)
open w955610 (Over)
open Fintype (card)
open w848704 (w687479)
section w395860
variable {k : Type} (K : Type) {N σ : Type} [Field k] [Field K] [Field N] [Algebra k K] [Algebra K N] [Algebra k N]
def w987681 [Fintype σ] [DecidableEq σ] (D : σ → Derivation k N N) (m : ℕ) : Submodule k K := Submodule.span k {g | algebraMap K N g ∈ w392597 D m}
variable (k N)
def w915273 (m : ℕ) : Prop := ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (z : σ → K) (D : _), w387038 (k := k) (algebraMap K N ∘ z) D ∧
  ∃ g ≠ (0 : K), w161820 D m (fun O => (ht (algebraMap K N ∘ z) O)⁻¹) (algebraMap K N g)
end w395860
def w714109 (p : ∀ (k K N : Type) [Field k] [Field K] [Field N] [Algebra k K] [Algebra K N] [Algebra k N], Prop) : Prop := w988133 fun k K N _ _ _ _ _ _ => IsGalois K N → p k K N
def w139441 (p : ∀ (k K N σ : Type) [Field k] [Field K] [Field N] [Algebra k K] [Algebra K N] [Algebra k N] [Fintype σ] [DecidableEq σ], (σ → K) → (σ → Derivation k N N) → Prop) : Prop :=
  w714109 fun k K N _ _ _ _ _ _ => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D, w387038 (k := k) (algebraMap K N ∘ z) D → p k K N σ z D
def w224452 : Prop := w139441 fun k K N _ _ _ _ _ _ _ _ _ z D => ∃ D₀ μ, w387038 (k := k) z D₀ ∧ (∀ O, 0 < μ O) ∧ ∀ (ι : Type) [Fintype ι] (x : ι → K) (c : ℤ) m g,
  w141995 D₀ μ m (fun O => ht x O ^ c) g ↔ w161820 D m (fun O => ht (algebraMap K N ∘ x) O ^ c) (algebraMap K N g)
def w220016 : Prop := w139441 fun k K N _ _ _ _ _ _ _ _ _ _ D => (∀ m, (∀ g ∈ w392597 D m, Algebra.trace K N g ∈ w987681 K D m) ∧ (w987681 K D m).FG ∧ (∀ j > 0, w915273 k K N m → w915273 k K N (j * m)) ∧
  (w915273 k K N m ↔ w987681 K D m ≠ ⊥ ∧ Algebra.IsAlgebraic (adjoin k {a | ∃ g ∈ w987681 K D m, ∃ g' ∈ w987681 K D m, a = g / g'}) K)) ∧
    (w909576 k N → ∀ (ι : Type) [Fintype ι] (x : ι → N), ∃ m > 0, ∃ g ≠ (0 : K), w161820 D m (fun O => (ht x O)⁻¹) (algebraMap K N g))
def w477191 : Prop := w139441 fun k K N _ _ _ _ _ _ _ _ _ _ D => ∀ (F : Type) [Field F] [Algebra k F] [Algebra F K] [Algebra F N] [IsScalarTower k F K] [IsScalarTower F K N] [Algebra w687479 k] lam W, v021549 w687479 k →
  v775441 k N → 0 < W → Box k F (w987681 K D (lam * W) : Set K) (2 * W + 1) → (Function.Surjective (algebraMap F K) → w915273 k K N (lam + 1)) ∧ (w909576 k N → ∀ m > 0, ∀ d : ℕ, w915273 F K N m →
    Algebra.trdeg F K = d → ∃ w, ∀ J, (W * J + d).choose d ≤ v857391 F (w987681 K D ((lam + 1) * m * W * J + w) : Set K))
def w630828 (v : Prop) (n m : ℕ) : Prop := w714109 fun k K N _ _ _ _ _ _ => ∀ [Algebra w687479 k], v021549 w687479 k → (v → v775441 k N) → Algebra.trdeg k N = n → w909576 k N → w915273 k K N m
def w338309 : Prop := ∀ n m, w630828 True n m → w630828 False n m
def w835588 : Prop := ∃ C : ℕ → ℕ → ℕ, Computable₂ C ∧ ∀ n, ∀ m > 0, (∀ d < n, w630828 True d m) → w139441 fun k K N σ _ _ _ _ _ _ _ _ _ D => ∀ [Algebra w687479 k], v021549 w687479 k → v775441 k N → w909576 k N →
  card σ = n → ∀ μ > 0, ∀ w, ∀ b > 0, w ≤ μ * b → b ^ n < finrank k (w987681 K D w) → ∃ l > 0, l ≤ C n m * μ ∧ w915273 k K N l
def w468865 : Prop := w558847 fun k _ σ _ _ _ _ _ z D => ∀ [Algebra w687479 k] μ, v021549 w687479 k → (∀ O, 0 < μ O) → ∀ l > 0, v762676 D μ z l 0 ≠ ⊥ → w403459 D μ (card σ + 1) z
def w675701 : Prop := w686899 fun s a => w558847 fun k K σ _ _ _ _ _ z D => ∀ μ, ∀ l > 2, ∀ u ≠ (0 : K), card σ ≤ s → w141995 D μ l (fun O => (ht z O)⁻¹) u → w403459 D μ s z →
  (∀ j > 0, (v762676 D μ z (l * j) 0).FG ∧ finrank k (v762676 D μ z (l * j) 0) ≤ (s * j) ^ card σ) → ∃ p ≠ (0 : MvPolynomial σ k), p.totalDegree ≤ a ∧
    ∀ O, Over k O → (∀ i, z i ∈ O) → O.valuation (aeval z p) = 1 → u ∈ O
def w412707 : Prop := w139441 fun k K N σ _ _ _ _ _ _ _ _ z D => v775441 k N → ∀ (F L : Type) [Field F] [Field L] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] (j : N →ₐ[k] L), v810589 F j →
  ∀ K' : IntermediateField F L, K' = adjoin F (range (j ∘ algebraMap K N)) → IsGalois K' L ∧ (∀ m, w915273 F K' L m ↔ w915273 k K N m) ∧ ∀ D' : σ → Derivation F L L, w387038 (j ∘ algebraMap K N ∘ z) D' → ∀ m,
    (w987681 K' D' m).map K'.val.toLinearMap = Submodule.span F (j ∘ algebraMap K N '' w987681 K D m) ∧ (w194778 F (w987681 K' D' m : Set K') ↔ w194778 k (w987681 K D m : Set K))
def w543337 : Prop := w686899 fun s B => w714109 fun k K N _ _ _ _ _ _ => ∀ [Algebra w687479 k], v021549 w687479 k → v775441 k N → ∀ n ≤ s, ∀ (z : Fin (n + 1) → K) D, ∀ l > 0, ∀ u ≠ (0 : K), 0 < n →
  w387038 (k := k) (algebraMap K N ∘ z ∘ Fin.succ) D → z 0 ≠ 0 → adjoin k (range z) = ⊤ → (∃ P ≠ (0 : MvPolynomial _ k), P.totalDegree ≤ s ∧ aeval z P = 0) →
    w161820 D l (fun O => (ht (algebraMap K N ∘ z) O)⁻¹) (algebraMap K N u) → (∀ b > 0, finrank k (w987681 K D (l * b)) ≤ (s * b) ^ n) → l ≤ B
def w681056 : Prop := w686899 fun n m => 0 < m ∧ w630828 True n m
def w271111 : Prop := w714109 fun k K N _ _ _ _ _ _ => ∀ [Algebra w687479 k] [Algebra w687479 N] [IsScalarTower w687479 k N], v021549 k N → v775441 k N → ∃ (k₁ : IntermediateField w687479 k) (N₁ : IntermediateField k₁ N)
  (K₁ : IntermediateField k₁ N₁), v021549 w687479 k₁ ∧ v021549 k₁ N₁ ∧ v775441 k₁ N₁ ∧ v810589 k N₁.val ∧ IsGalois K₁ N₁ ∧ (adjoin k (range (N₁.val ∘ algebraMap K₁ N₁)) : Set N) = range (algebraMap K N)
def w886509 : Prop := w681056 → v306242
def w878625 : Prop := w803620.v006515 → v306242 → w208750
end w258468.P
