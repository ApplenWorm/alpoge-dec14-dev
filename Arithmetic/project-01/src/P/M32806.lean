import P.M57935
import P.M73333
import P.M19154

set_option autoImplicit false
noncomputable section
namespace w803620
open IntermediateField GT w955610 w740347.w196953.J Submodule Set Filter Module MvPowerSeries
section w395860
variable {k F K σ : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] [Fintype σ] [DecidableEq σ]
structure w169058 (t : σ → F) (D : σ → Derivation k F F) (τ : F →ₐ[k] MvPowerSeries σ F) : Prop extends w387038 t D where
  const : ∀ f, constantCoeff (τ f) = f
  w107538 : ∀ f i α, coeff α (τ (D i f)) = (α i + 1) * coeff (α + Finsupp.single i 1) (τ f)
variable (τ : F →ₐ[k] MvPowerSeries σ F)
def v762676 {ι : Type} [Fintype ι] (u : ι → K) (c : ι → F) : MvPowerSeries σ K := ∑ i, C (u i) * map (algebraMap F K) (τ (c i))
def w380327 (U : Set K) : Set (MvPowerSeries σ K) := {s | ∃ (n : ℕ) (u : Fin n → K) (c : Fin n → F), range u ⊆ U ∧ s = v762676 τ u c}
variable (k F) in
def Box (U : Set K) (N : ℕ) : Prop := ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (t : σ → F) (D : _) (τ : _) (ω : σ → ℕ) (γ : σ →₀ ℕ), w169058 (k := k) t D τ ∧ (∀ i, 0 < ω i ∧ γ i = N) ∧
  ∃ s ∈ w380327 τ U, coeff γ s ≠ 0 ∧ ∀ γ' ≠ γ, coeff γ' s ≠ 0 → Finsupp.weight ω γ < Finsupp.weight ω γ'
def w163397 (U : Submodule k K) (a : ℕ) : Prop := ∀ (L : Type) [Field L] [Algebra k L] (x : K →ₐ[k] L) (f : F →ₐ[k] L), (∀ j > 0, ∀ n (u : Fin n → K) c, range u ⊆ (U ^ j :) →
  (a * j : ℕ) ≤ (v762676 τ u c).order → ∑ i, x (u i) * f (c i) = 0) → ∀ c, IsAlgebraic x.fieldRange (f c)
def w993584 (U : Submodule k K) (T : ℕ) : Prop := ∀ j > 0, ∀ s ∈ w380327 τ ((U ^ j :) : Set K), s ≠ 0 → s.order ≤ (T * j : ℕ)
def w047340 [LinearOrder σ] (U : Set K) : Set (σ →₀ ℕ) := {γ | ∃ s ∈ w380327 τ U, coeff γ s ≠ 0 ∧ ∀ γ', coeff γ' s ≠ 0 → toDegLex γ ≤ toDegLex γ'}
variable (F) in
def v857391 (U : Set K) : ℕ := finrank F (span F U)
variable (k) in
def w194778 (U : Set K) : Prop := adjoin k {a | ∃ g ∈ U, ∃ g' ∈ U, a = g / g'} = ⊤
def w392597 (D : σ → Derivation k K K) (m : ℕ) : Submodule k K := w296947 D m fun _ => 1
variable (k K) in
def v080436 (m : ℕ) : Prop := ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (z : σ → K) (D : _), w387038 (k := k) z D ∧ ∃ g ≠ 0, w161820 D m (fun O => (ht z O)⁻¹) g
end w395860
def w817750 (p : ∀ (k F K : Type) [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] (q : ℕ), (F →ₐ[k] MvPowerSeries (Fin q) F) → Submodule k K → Prop) : Prop :=
  w988133 fun k F K _ _ _ _ _ _ => v021549 k K → v775441 k K → ∀ q t D τ U, w169058 t D τ → U.FG → p k F K q τ U
def w968590 (p : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n : ℕ), (K →ₐ[k] MvPowerSeries (Fin n) K) → Submodule k K → Prop) : Prop :=
  w046856 fun k K _ _ _ => v775441 k K → ∀ n t D τ U, w169058 t D τ → U.FG → p k K n τ U
def w785269 : Prop := (w558847 fun _ _ _ _ _ _ _ _ t D => (∃ τ, w169058 t D τ) ∧ ∀ τ, w169058 t D τ → ∀ i, τ (t i) = C (t i) + X i) ∧
  w817750 fun k F K _ _ _ _ _ _ _ τ _ => ∀ n (u : Fin n → K) (c : Fin n → F), v762676 τ u c = 0 ↔ ∑ i, u i ⊗ₜ[k] c i = 0
def w872537 : Prop := w046856 fun k L _ _ _ => ∀ (A B σ σ' ι : Type) [Field A] [Field B] [Algebra k A] [Algebra k B] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype ι]
  (t : σ → A) D τ (t' : σ' → B) D' τ' (a : A →ₐ[k] L) (b : B →ₐ[k] L) (u : ι → A) (c : ι → B) (n : ℕ), w169058 (k := k) t D τ → w169058 (k := k) t' D' τ' →
    (∀ α, α.degree < n → ∑ i, a (u i) * b (coeff α (τ' (c i))) = 0) → ∀ α, α.degree < n → ∑ i, a (coeff α (τ (u i))) * b (c i) = 0
def w771207 : Prop := w046856 fun F K _ _ _ => ∀ (U : Submodule F K) (d : ℕ), U.FG → Algebra.trdeg F K ≤ d → (∃ C, ∀ j, finrank F (U ^ j :) ≤ C * (j + 1) ^ d) ∧
  (U ≠ ⊥ → ∃ᶠ j in atTop, finrank F (U ^ (3 * j) :) ≤ 2 * 3 ^ d * finrank F (U ^ j :))
def w920300 : Prop := w817750 fun k F K _ _ _ _ _ _ q τ U => IsLowerSet (w047340 τ (U : Set K)) ∧ (∀ s ∈ w380327 τ (U : Set K), s ≠ 0 → ∃ γ ∈ w047340 τ (U : Set K), s.order = γ.degree) ∧
  ∀ B N, (∀ γ ∈ w047340 τ (U : Set K), γ.degree ≤ B) → N * (B + 1) ^ (q - 1) < (w047340 τ (U : Set K)).ncard → Box k F ((U ^ q :) : Set K) N
def w453838 : Prop := w968590 fun k K _ _ _ n τ U => (∀ b, b ^ n < finrank k U → ∃ s ∈ w380327 τ (U : Set K), s ≠ 0 ∧ (b : ℕ) ≤ s.order) ∧ (∃ T, w993584 τ U T) ∧
  ∀ b > 0, ∀ c > 0, (∃ s ∈ w380327 τ (U : Set K), s ≠ 0 ∧ (b : ℕ) ≤ s.order) → ∃ j > 0, ∃ a, b * j ≤ c * a ∧ w993584 τ (U ^ j) (2 * c * a) ∧
    ∃ s ∈ w380327 τ ((U ^ j :) : Set K), s ≠ 0 ∧ (c * a : ℕ) ≤ s.order
def w811979 : Prop := w046856 fun k K _ _ _ => v021549 k K → ∀ (ρ ρ' : ∀ (L : Type) [Field L] [Algebra k L], (K →ₐ[k] L) → (K →ₐ[k] L) → Prop) (d : ℕ),
  (∀ (L L' : Type) [Field L] [Algebra k L] [Field L'] [Algebra k L'] (α : L →ₐ[k] L') x x', ρ L' (α.comp x) (α.comp x') ↔ ρ L x x') →
  (∀ (L : Type) [Field L] [Algebra k L] x x', (∀ x'', ρ L x x' → ρ L x' x'' → ρ' L x x'') ∧ (ρ' L x x' → Algebra.trdeg x.fieldRange (adjoin x.fieldRange (range x')) ≤ d)) →
  ∀ (L : Type) [Field L] [Algebra k L] x x', ρ L x x' → Algebra.trdeg x.fieldRange (adjoin x.fieldRange (range x')) = d →
    ∃ F : IntermediateField k K, v775441 F K ∧ Algebra.trdeg F K = d ∧ ∀ a ∈ F, IsAlgebraic x.fieldRange (x' a)
def w250492 : Prop := w968590 fun k K _ _ _ n τ U => ∀ a > 0, (∃ s ∈ w380327 τ (U : Set K), s ≠ 0 ∧ (2 ^ n * a : ℕ) ≤ s.order) → ∃ F : IntermediateField k K, F ≠ ⊥ ∧ v775441 F K ∧
  ∀ q (t : Fin q → F) D τ', w169058 (k := k) t D τ' → w163397 τ' U a ∧ ∀ T, w993584 τ U T → w993584 τ' U T
def w823793 : Prop := w817750 fun _ _ K _ _ _ _ _ _ q τ U => ∀ a, w163397 τ U a → ∃ j > 0, ∃ (S : Finset (MvPowerSeries (Fin q) K)) (N : ℕ),
  (∀ s ∈ S, s ∈ w380327 τ ((U ^ j :) : Set K) ∧ (a * j : ℕ) ≤ s.order) ∧ ∀ i, X i ^ N ∈ Ideal.span (S : Set (MvPowerSeries (Fin q) K))
def w171515 : Prop := w817750 fun k F K _ _ _ _ _ _ q τ U => U ≠ ⊥ → w194778 k (U : Set K) → 0 < q → ∀ (a N : ℕ) (S : Finset (MvPowerSeries (Fin q) K)), (∀ s ∈ S, s ∈ w380327 τ (U : Set K) ∧ a ≤ s.order) →
  (∀ i, X i ^ N ∈ Ideal.span (S : Set (MvPowerSeries (Fin q) K))) → ∀ᶠ j in atTop, (w047340 τ ((U ^ (3 * j) :) : Set K)).Finite →
    v857391 F ((U ^ j :) : Set K) * (a * j + q - 1).choose q ≤ (w047340 τ ((U ^ (3 * j) :) : Set K)).ncard * v857391 F ((U ^ (3 * j) :) : Set K)
def w826593 : Prop := ∀ n₀, ∃ c, w046856 fun k K _ _ _ => v021549 k K → v775441 k K → ∀ n ≤ n₀, Algebra.trdeg k K = (n : ℕ) → ∀ (U B : Submodule k K) b i, U.FG → B.FG → B ≠ ⊥ → w194778 k (B : Set K) →
  0 < b → 0 < i → b ^ n < finrank k U → ∃ F : IntermediateField k K, F ≠ ⊥ ∧ v775441 F K ∧ ∃ j > 0, ∃ N, Box k F (((U ^ i * B) ^ j :) : Set K) N ∧ b * i * j ≤ c * N
def w204995 : Prop := w846000 → w785269 → w771207 → w920300 → w453838 → w250492 → w823793 → w171515 → w826593
def w230998 : Prop := w988133 fun k F K _ _ _ _ _ _ => ∀ (U : Submodule k K) N, (U ≠ ⊥ → Box k k (U : Set K) N) ∧ (Box k F (U : Set K) N →
  (∀ j, ∀ N' ≤ j * N, Box k F ((U ^ j :) : Set K) N') ∧ (∀ c ≠ 0, ∀ U' : Set K, (∀ u ∈ U, c * u ∈ U') → Box k F U' N) ∧
  ∀ (F' : Type) [Field F'] [Algebra k F'] [Algebra F F'] [Algebra F' K] [IsScalarTower k F F'] [IsScalarTower F F' K] (U' : Submodule k K),
    Box F F' (span F (U' : Set K) : Set K) N → Box k F' ((U * U' :) : Set K) N)
def w992987 : Prop := w170348 fun k F L K _ _ _ _ _ _ _ _ j => v775441 k K → v810589 F j → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D D' m,
  w387038 (k := k) z D → w387038 (k := F) (j ∘ z) D' → w392597 D' m = span F (j '' w392597 D m)
def w942037 : Prop := w558847 fun k K σ _ _ _ _ _ _ D => ∀ m, (w392597 D m).FG ∧ (∀ m', w392597 D m * w392597 D m' ≤ w392597 D (m + m')) ∧ (∀ σ' [Fintype σ'] [DecidableEq σ'] (z' : σ' → K) D', w387038 (k := k) z' D' →
    ∃ c ≠ 0, ∀ m g, g ∈ w392597 D m ↔ c ^ m * g ∈ w392597 D' m) ∧ (v080436 k K m ↔ w392597 D m ≠ ⊥ ∧ Algebra.IsAlgebraic (adjoin k {a | ∃ g ∈ w392597 D m, ∃ g' ∈ w392597 D m, a = g / g'}) K) ∧
  (v080436 k K m → (∀ j > 0, v080436 k K (j * m)) ∧ Box k K (w392597 D (Fintype.card σ * m) : Set K) 1) ∧ (w909576 k K → ∃ m > 0, w392597 D m ≠ ⊥ ∧ w194778 k (w392597 D m : Set K))
end w803620
