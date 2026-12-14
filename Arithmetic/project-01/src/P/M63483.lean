import P.M70309
import P.M68735
import P.M39044
import P.M29007

noncomputable section
namespace w439130.v274497
open MvPolynomial NumberField Module w439130.V w439130.V.v817492 w439130.V.w618655 w439130.One w439130.w906888 w439130.w906888.w487073
open w439130.V.w214750.v126221 (subst)
open w351061 (ht w719260)

section Defs
variable {k : Type} [Field k] {d : ℕ} (𝓛 : v963597 (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k)
def w960950 : Prop := w991101 (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) a
def w397901 (v : Matrix (Fin 𝓛.s) (Fin d) k) : Prop := (∀ i j, v i (𝓛.e j) = if i = j then 1 else 0) ∧
  ∀ b, ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l, w021680 c a (pderiv (.inr l) (𝓛.R i)) * v b l = 0
end Defs

def w116457 : Prop := ∀ (k : Type) [Field k] (d : ℕ) (𝓛 : v963597 (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k),
  w960950 𝓛 c a → ∃ v, w397901 𝓛 c a v

def w446080 : Prop := ∀ (k ι : Type) [Field k] [Fintype ι] (T : Finset ι) (ρ : ι → MvPolynomial ι k) (a u : ι → k),
  w991101 T ρ a → (∀ i ∉ T, ∑ l, u l * aeval a (pderiv l (ρ i)) = 0) → ∃ γ : ι → PowerSeries k,
    (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧ PowerSeries.coeff 1 (γ l) = u l) ∧ ∀ i ∉ T, aeval γ (ρ i) = 0

def w634614 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g : ℕ) (𝓛 : v963597 (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k)
  (h : ℝ), 𝓛.v074912 g → w960950 𝓛 c a → w739731 g h (a ∘ 𝓛.e) → ∃ (w172253 : v963597 (Fin d) 0) (c' : w172253.γ → k),
    w172253.v074912 ((g + 2) ^ (d + 3)) ∧ w960950 w172253 c' a ∧ w172253.s + 1 = 𝓛.s ∧ v319926 c' ≤ v319926 c + (g + 1) ^ d * h

variable (b : ℕ) (G : ℕ → ℕ)

def w336088 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g : ℕ) (𝓛 : v963597 (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k),
  d ≤ b → 𝓛.v074912 g → w960950 𝓛 c a → 𝓛.s = 0 → ∑ l, ht (a l) + d < G g * v319926 c

def w094405 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g N : ℕ) (𝓛 : v963597 (Fin d) 0) (c : 𝓛.γ → k)
  (a : Fin d → k) (v : Matrix (Fin 𝓛.s) (Fin d) k) (ξ : Fin N → MvPolynomial (Fin d) ℤ), d ≤ b → 𝓛.v074912 g → w960950 𝓛 c a →
  w397901 𝓛 c a v → (∀ i, v992012 g (ξ i)) → w739731 (G g) (G g * v319926 c) (a ∘ 𝓛.e) ∨ w419946 ξ a v

def w679797 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g e N : ℕ) (𝓛 : v963597 (Fin d) 0) (c : 𝓛.γ → k)
  (a : Fin d → k) (v : Matrix (Fin 𝓛.s) (Fin d) k) (ξ : Fin N → MvPolynomial (Fin d) ℤ), 0 < e → e ≤ g → 𝓛.v074912 g →
  w960950 𝓛 c a → w397901 𝓛 c a v → (∀ i, v992012 e (ξ i)) → (∀ i, a (𝓛.e i) ≠ 0) →
  ∃ (r : ℕ) (w172253 : v963597 (Fin 𝓛.s) r) (c' : w172253.γ → k) (x : Fin 𝓛.s ⊕ Fin r → k) (V : _) (A : _)
    (f : {i // aeval a (ξ i) ≠ 0} → Fin 𝓛.s ⊕ Fin r), 0 < r ∧ 𝓛.s + r ≤ d + N + 1 ∧ w172253.s = 𝓛.s ∧ w172253.v074912 (2 * g + 1) ∧
    v319926 c' = v319926 c ∧ w588642 w172253 c' x V A ∧ x ∘ .inl = a ∘ 𝓛.e ∧
    (∀ i, x (f i) = aeval a (ξ i) ∧ ∀ j, V j (f i) = ∑ l, aeval a (pderiv l (ξ i)) * v j l) ∧
    ∀ l, ∃ P : MvPolynomial (Fin d) ℤ, v992012 e P ∧ x l = aeval a P

def w111832 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ)
  (x₀ : F), finrank k F = d → ht x₀ ≤ ∑ l, ht (w913974 k d x₀ l) + d ∧
    ∀ (e : ℕ) (P : MvPolynomial (Fin d) ℤ), v992012 e P → ht (aeval (w913974 k d x₀) P) ≤ e * d ^ 2 * (ht x₀ + 1) + e

def w096169 : Prop := ∀ (k σ ι ι' : Type) [Field k] [NumberField k] [Fintype σ] [DecidableEq σ] (f : ι → ι') (x : ι' → k)
  (V : Matrix σ ι' k) (g g' : ℝ), g' ≤ g → w360535 (x ∘ f) (V.submatrix id f) g → w360535 x V g'

def w151413 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d n L Q : ℕ) (x₀ : F)
  (𝓛 : v963597 (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 → 𝓛.v074912 (2 ^ 2 ^ L) →
  w960950 𝓛 c (w913974 k d x₀) → 0 < 𝓛.s → d + n + 2 ≤ L → ht x₀ / (n + 2) ≤ w481695 x₀ →
  ((Q + 2) ^ 2 ^ 2 ^ w476793 d n L : ℕ) * (v319926 c + w067547 (2 ^ 2 ^ w476793 d n L) k) ≤ ht x₀ →
  w739731 (2 ^ 2 ^ w476793 d n L) (ht x₀ / (Q + 1)) (w913974 k d x₀ ∘ 𝓛.e)

def v075329 (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, L => v538031 d 3 (2 ^ 2 ^ L)
  | s + 1, L => (2 * (2 ^ 2 ^ w476793 d n L + 1) ^ d * v075329 d n s (w476793 d n L + d + 3) + 2) ^ 2 ^ 2 ^ w476793 d n L

def w236386 (d n : ℕ) : ℕ := 2 * v075329 d n d (d + n + 2)
def w497112 (d n : ℕ) : ℕ := 2 ^ 2 ^ (fun L => w476793 d n L + d + 3)^[d] (d + n + 2)

def w789465 : Prop := v633830.v468098 → w634614
def w030649 : Prop := ∀ b G G', v817492.v155653 b G G' → w805659.w210951 G → w737740 b G → w336088 b G'
def w342763 : Prop := w446080 → ∀ b G G', v817492.v155653 b G G' → w332159 G → w737740 b G →
  w094405 b G'
def w678471 : Prop := w155274 → w575420 → w116457 → (∀ d, w094405 d (v538031 d 3)) → w679797 →
  w111832 → w096169 → v625783 → w885023 → w151413
def w631774 : Prop := w155274 → w634614 → (∀ d, w336088 d (v538031 d 3)) → w111832 → w151413 →
  ∀ d n : ℕ, w412950 d n (w236386 d n) (w497112 d n)
def w224391 : Prop := w575420 → ∀ d n : ℕ,
  w236386 d n ≤ w719260 3 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) ∧
  w497112 d n ≤ w719260 2 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1))

end w439130.v274497
