module

public import P.M52190
public import P.M51577
public import P.M44762
public import P.M38826

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w357961.w080701 w903466 w904492

def w555471 : Prop :=
  ∃ c : ℕ, ∀ (w : w178017) (sc : w816080) (g : w566519), w111917 c sc g →
    ∀ (q₀ : Nat.Primes), (q₀ : ℝ) ≤ sc.T →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁),
      (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ sc.T →
    ∀ (a : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0), (∀ α, w849085 sc.n (a α)) → (∀ α, g.w616240 (a α)) →
      (∀ α m μ, a α m μ ≤ 1) →
    ∀ (w056814 lo hi : ℝ), g.β ≤ w056814 → w056814 ≤ g.β * sc.T ^ 2 → g.β ≤ lo → lo ≤ hi → hi ≤ g.β * sc.T ^ 2 →
      hi / lo ≤ q₀ * (1 - 1 / sc.T) →
      (∀ m μ, a (some (.inr j)) m μ ≤ a none m μ ∧ a none (m + 1) μ ≤ a (some (.inr j)) m μ) →
      (∀ m μ, (a none m μ : ℝ) - a (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
        g.β / sc.T ^ 2 ≤ w056814 * ((a none m μ : ℝ) - a (some (.inr j)) m μ) ∧
        w056814 * ((a none m μ : ℝ) - a (some (.inr j)) m μ) ≤ μ) →
    ∀ (N : ℕ) [NeZero N] (w743383 w700772 : Type) [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772]
      (X : w131897 → ZMod N) (T₀ : w131897 → w743383) (T₁ : w131897 → w700772),
      (Fintype.card w743383 : ℝ) ≤ Real.exp sc.T → (Fintype.card w700772 : ℝ) ≤ Real.exp sc.T →
      w369767 (fun ω => (X ω, T₀ ω, T₁ ω)) →
    ∀ (w340002 : σ₀ ⊕ σ₁ → ℕ) [∀ β, NeZero (w340002 β)] (U : ∀ β, w131897 → ZMod (w340002 β)),
      (∀ β, w369767 (U β)) → (∀ a, w704569 (U (.inl a)) T₀) → (∀ b, w704569 (U (.inr b)) T₁) →
      (∀ β, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ w340002 β ∧ (w340002 β : ℝ) ≤ Real.exp sc.T) →
      (∀ P ∈ sc.ω.S, ∃ E : σ₀ ⊕ σ₁ → w131897 → ZMod ((P : ℕ) ^ sc.n), w369767 (fun ω β => E β ω) ∧
        ∀ β, v780494 (fun ω => E β ω ≠ w398963 _ (w136914 (U β)) ω) ≤ sc.τ / 4) →
      (w340002 (.inr j) : ℝ) * sc.T ^ c ≤ N → (N : ℝ) ≤ Real.exp sc.T →
    ∀ (u u' : ℤ), u ≡ u' [ZMOD (q₀ : ℕ)] → Real.log (1 + |u|) ≤ sc.T → Real.log (1 + |u'|) ≤ sc.T →
    ∀ (V₀ V₀' : w131897 → ℤ), Loc V₀ → Loc V₀' →
      v780494 (fun ω => V₀ ω ≠ w136914 X ω + u * w136914 (U (.inr j)) ω) ≤ sc.τ / 4 →
      v780494 (fun ω => V₀' ω ≠ w136914 X ω + u' * w136914 (U (.inr j)) ω) ≤ sc.τ / 4 →
    ∀ x x' : w.A.M.F,
      w.w937997 sc a (fun α => α.elim V₀ fun β => w136914 (U β)) x →
      w.w937997 sc a (fun α => α.elim V₀' fun β => w136914 (U β)) x' →
      dist ((w.A.pl q₀).v885041 (w056814.toNNReal • x)) ((w.A.pl q₀).v885041 (w056814.toNNReal • x')) ≤ g.β / sc.T

namespace w178017
variable (w : w178017) {σ : Type} [Fintype σ] [DecidableEq σ]

def w062698 (ω : v052466) (n : ℕ) (ε e τ : ℝ) (a : σ → ℕ → ℝ → ℝ≥0) (V : σ → w131897 → ℤ) (x : w.A.M.F) : Prop :=
  ω.w953472 ε fun P => ∀ E : σ → w131897 → ZMod ((P : ℕ) ^ n), w369767 (fun ω α => E α ω) →
    (∀ α, v780494 (fun ω => E α ω ≠ w398963 _ (V α) ω) ≤ τ) → dist (w.A.w420401 P x) (w.v896483 P n a E) ≤ e

end w178017

def w026286 {σ : Type} [DecidableEq σ] {m : ℕ} (E : σ → w131897 → ZMod m) (i j : σ) (s : ZMod m) :
    σ → w131897 → ZMod m :=
  Function.update E i fun ω => E i ω + s * E j ω

def w341241 (p n : ℕ) [Fact p.Prime] {σ : Type} [Fintype σ] (b : σ → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ α, Cone.v376252 p n (b α) (b α)

def w659544 (p n : ℕ) [Fact p.Prime] {σ : Type} [Fintype σ] (b : σ → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ α, Cone.v296260 p n (b α)

def w517651 (p n : ℕ) (a c : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in w357961.w560388.v383305 p, ((a m μ : ℝ) - c m μ)

def w808611 (n : ℕ) {σ : Type} [Fintype σ] (b : σ → ℕ → ℝ → ℝ≥0) : ℝ := ∑ α, w081091 n (b α) (b α)

def w501510 (n : ℕ) {σ : Type} [Fintype σ] (b : σ → ℕ → ℝ → ℝ≥0) : ℝ := ∑ α, w604244 n (b α)

def w217650 (n : ℕ) (a c : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), ((a m μ : ℝ) - c m μ)

end w883580
