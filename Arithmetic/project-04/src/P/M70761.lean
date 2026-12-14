import Mathlib
set_option autoImplicit false
open Polynomial Filter IntermediateField
open scoped ENNReal
noncomputable section
namespace w744256
abbrev w340002 : Type := AlgebraicClosure ℚ

def w767836 {k : Type} [Field k] (f : k[X]) : Prop :=
  ∃ p q c : k, (f - C p) * (f - C q) = C c * ((X - C p) * (X - C q)) * derivative f ^ 2

structure v691239 (Ω : Type) [Field Ω] [Algebra w340002 Ω] where
  S : IntermediateField w340002 Ω
  K : IntermediateField w340002 Ω
  ht : Ω → ℝ≥0∞
  fin : ∀ a ∈ S, ht a ≠ ⊤
  w356766 : ∀ a, a ∈ K ↔ a ∈ S ∧ ht a = 0
  add : ∀ a b, ht (a + b) ≤ ht a + ht b
  mul : ∀ a b, ht (a * b) ≤ ht a + ht b
  inv : ∀ a, ht a⁻¹ = ht a
  rat : ∀ (p q : Polynomial K) (a : Ω), IsCoprime p q → aeval a q ≠ 0 →
    ht (aeval a p / aeval a q) = (max p.natDegree q.natDegree : ℕ) * ht a
  root : ∀ (p : Polynomial Ω) (a : Ω), p.Monic → p.eval a = 0 → ht a ≤ ∑ i ∈ Finset.range p.natDegree, ht (p.coeff i)
  box : ∀ (a b s z : Ω) (m n : ℕ), s ≠ 0 →
    s ∈ Submodule.span K {c | ∃ i ≤ m, ∃ j ≤ n, c = a ^ i * b ^ j} →
    s * z ∈ Submodule.span K {c | ∃ i ≤ m, ∃ j ≤ n, c = a ^ i * b ^ j} → ht z ≤ m * ht a + n * ht b
  w324956 : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (y : ι → Ω) (g : Ω) (δ : Derivation w340002 Ω Ω) (i : ι),
    AlgebraicIndependent w340002 y → (∀ j, y j ∈ S) → g ∈ S → IsAlgebraic (adjoin w340002 (Set.range y)) g →
    (∀ j, δ (y j) = if j = i then 1 else 0) → ht (δ g) ≤ 2 * (ht g + ∑ j, ht (y j))

structure w143928 {Ω : Type} [Field Ω] [Algebra w340002 Ω] (H : v691239 Ω) where
  f : w340002[X]
  two : 2 ≤ f.natDegree
  z : ℕ → Ω
  mem : ∀ a, z a ∈ H.S
  step : ∀ a, aeval (z (a + 1)) f = z a
  pos : H.ht (z 0) ≠ 0

def w004499 {Ω : Type} [Field Ω] [Algebra w340002 Ω] (f : w340002[X]) (x : Ω) : Ω :=
  aeval x (derivative^[3] f) / aeval x (derivative f) - 3 / 2 * (aeval x (derivative^[2] f) / aeval x (derivative f)) ^ 2

def w676758 (K : Type) [Field K] {Ω : Type} [Field Ω] [Algebra K Ω] {ι : Type} (y : ι → Ω) : Prop :=
  ¬ AlgebraicIndependent K y ∧ ∀ i : ι, AlgebraicIndependent K fun j : {j : ι // j ≠ i} => y j.1

def w153461 {I ι : Type} (U : Ultrafilter I) (ξ : ι → I → w340002) : Prop :=
  ∃ P : MvPolynomial ι w340002, P ≠ 0 ∧ ∀ᶠ t in U, MvPolynomial.eval (fun i => ξ i t) P = 0

def w059429 (f : w340002[X]) (x : w340002) (n : ℕ) : w340002 := (fun a => f.eval a)^[n] x
def w678145 (f : w340002[X]) (x : w340002) : Prop := Function.Injective (w059429 f x)

def w694117 {I : Type} (U : Ultrafilter I) (m n : I → ℕ) : Prop :=
  ∃ (a b : ℕ) (c : ℤ), 0 < a ∧ 0 < b ∧ ∀ᶠ t in U, (a : ℤ) * m t - b * n t = c

def v174850 {I : Type} (w : I → w340002) : Prop :=
  ∃ (r : ℕ) (β : Fin r → w340002) (N : I → Fin r → ℤ), (∀ j, β j ≠ 0) ∧ ∀ t, w t = ∏ j, β j ^ N t j

def w594461 (f g : w340002[X]) : Prop := ∀ (I : Type) (U : Ultrafilter I) (x y : w340002) (m n : I → ℕ),
  w678145 f x → w678145 g y → Tendsto m U atTop → Tendsto n U atTop →
  w153461 U ![fun t => w059429 f x (m t), fun t => w059429 g y (n t)] → w694117 U m n

def v658437 {ι : Type} (f : ι → w340002[X]) : Prop := ∀ (I : Type) (U : Ultrafilter I) (s : Finset ι) (x : ι → w340002)
  (n : ι → I → ℕ), (∀ i ∈ s, w678145 (f i) (x i) ∧ Tendsto (n i) U atTop) →
  w153461 U (fun i : {i // i ∈ s} => fun t => w059429 (f i.1) (x i.1) (n i.1 t)) →
  ∃ s' ⊆ s, (∀ i ∈ s', ∀ j ∈ s', w694117 U (n i) (n j)) ∧ w153461 U (fun i : {i // i ∈ s'} => fun t => w059429 (f i.1) (x i.1) (n i.1 t))
end w744256
