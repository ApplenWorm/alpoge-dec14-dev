import P.M07047
import P.M84161

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w439130.E
open w357961 w357961.w075803

def w813899 : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → v936915) (z : σ → ℝ) (π : ℝ),
  w931289 Z z π → ∀ e : τ ↪ σ, w931289 (Z ∘ e) (z ∘ e) π

def w215313 : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → v936915) (z : σ → ℝ) (π : ℝ),
  w931289 Z z π → ∀ α, v686540 (Z α) (z α) π

def w495817 : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → v936915) (z : σ → ℝ) (π : ℝ),
  w931289 Z z π → ∀ g : w354531, w931289 (w060389 g Z) z π

def w000614 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → v936915) (z : σ → ℝ) (π π' : ℝ),
  w931289 Z z π → (∀ α, Loc (Z' α)) → w932892 Z Z' π' → w931289 Z' z (π + π')

def w985487 : Prop := ∀ {σ τ : Type} [Fintype σ] (Z Z' : σ → v936915) (π : ℝ), w932892 Z Z' π →
  ∀ f : τ → (σ → ℤ) → ℤ, w932892 (fun β ω => f β fun α => Z α ω) (fun β ω => f β fun α => Z' α ω) π

def w811451 : Prop := ∀ (X : v936915) (x π : ℝ), v686540 X x π → v780494 (fun ω => Real.exp x < |(X ω : ℝ)|) ≤ π

def w155230 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → v936915) (z : σ → ℝ) (π : ℝ), w931289 Z z π →
  ∀ (α : σ) (f : (σ → ℤ) → ℤ), DependsOn f ({α}ᶜ : Set σ) → ∀ N : ℝ,
    (∀ v : σ → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) → |(f v : ℝ)| ≤ N) →
    w931289 (Function.update Z α fun ω => Z α ω + f fun β => Z β ω) z (π + 2 * N / Real.exp (z α))

def w610198 : Prop := ∀ {τ : Type} [Fintype τ] (I : Finset v642603) (w : τ → ℝ),
  ∃ (V : τ → v936915) (I' : Finset v642603), Disjoint I I' ∧ w153885 V w I'

def w633938 : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → v936915) (z : σ → ℝ) (π π' : ℝ)
  (V Y : τ → v936915) (w N : τ → ℝ) (I I' : Finset v642603),
  w153885 V w I' → Disjoint I I' → (∀ β, DependsOn (Y β) (I : Set v642603)) → (∀ α, DependsOn (Z α) (I : Set v642603)) →
  w931289 Z z π → (∀ β, 0 ≤ N β) → v780494 (fun ω => ∃ β, N β < |(Y β ω : ℝ)|) ≤ π' →
  w931289 (Sum.elim Z fun β ω => V β ω + Y β ω) (Sum.elim z w) (π + π' + ∑ β, 2 * N β / Real.exp (w β))

def w482564 : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z Z' : σ → v936915) (V V' : τ → v936915) (w : τ → ℝ)
  (I I' K K' : Finset v642603),
  w153885 V w I' → w153885 V' w K' → Disjoint I I' → Disjoint K K' → (∀ α, DependsOn (Z α) (I : Set v642603)) →
  (∀ α, DependsOn (Z' α) (K : Set v642603)) → v008408 Z = v008408 Z' → v008408 (Sum.elim Z V) = v008408 (Sum.elim Z' V')

def w773165 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → v936915) (I : Finset v642603) (π : ℝ),
  (∀ α, DependsOn (Z α) (I : Set v642603)) → (∀ α, DependsOn (Z' α) (I : Set v642603)) → w514042 (v008408 Z) (v008408 Z') ≤ π →
  ∃ g : w354531, Renaming g.1 I ∧ w932892 (w060389 g Z) Z' π

def w475806 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → v936915) (π : ℝ),
  (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) → w514042 (v008408 Z) (v008408 Z') ≤ π → ∃ g : w354531, w932892 (w060389 g Z) Z' π

def w773895 : Prop := ∀ (X : v936915) (x π : ℝ), v686540 X x π → 0 ≤ x →
  ∃ g : w354531, v780494 (fun ω => w205776 g (w080701.v339805 x 0) ω ≠ X ω) ≤ π

def w403694 : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → v936915) (z : σ → ℝ) (π : ℝ), w931289 Z z π →
  ∀ Q : σ → ℕ, (∀ α, 1 ≤ Q α) → v949032 Z Q (π + ∑ α, if Q α = 1 then 0 else 2 * (Q α : ℝ) / Real.exp (z α))

def w635305 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → v936915) (π : ℝ),
  (∀ α, Loc (Z α)) → v949032 Z (fun _ => q) π → ∃ E, w395727 q Z E π

def w786550 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → v936915) (I K : Finset v642603) (π : ℝ),
  (∀ α, DependsOn (Z α) (I : Set v642603)) → v949032 Z (fun _ => q) π →
  ∃ (E : σ → w131897 → ZMod q) (I' : Finset v642603), Disjoint K I' ∧ (∀ α, DependsOn (E α) ((I : Set v642603) ∪ I')) ∧ w395727 q Z E π

def w623570 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z Z' : σ → v936915) (E : σ → w131897 → ZMod q)
  (p π : ℝ), w395727 q Z E p → w932892 Z Z' π → w395727 q Z' E (p + π)

def w048154 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → v936915) (E : σ → w131897 → ZMod q) (p : ℝ),
  w395727 q Z E p → (∀ α, Loc (Z α)) → ∀ g : w354531, w395727 q (w060389 g Z) (fun α => w205776 g (E α)) p

def w525532 : Prop := ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (q : ℕ) [NeZero q]
  (Z : σ → v936915) (E : σ → w131897 → ZMod q) (p : ℝ) (Y : τ → v936915) (Φ : (σ → ZMod q) →+ (τ → ZMod q)),
  w395727 q Z E p → Function.Surjective Φ → (∀ ω, Φ (fun α => (Z α ω : ZMod q)) = fun β => (Y β ω : ZMod q)) →
  w395727 q Y (fun β ω => Φ (fun α => E α ω) β) p

def w026749 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → v936915) (E : σ → w131897 → ZMod q) (p : ℝ)
  (α γ : σ) (β χ : ℤ), w395727 q Z E p → α ≠ γ → IsUnit (β : ZMod q) →
  w395727 q (w519805 Z α γ β χ) (Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω) p

def w183959 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → v936915) (E' : σ → w131897 → ZMod q) (p : ℝ)
  (α γ : σ) (β χ : ℤ), α ≠ γ → IsUnit (β : ZMod q) → w395727 q (w519805 Z α γ β χ) E' p →
  ∃ E, w395727 q Z E p ∧ E' = Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω

def w167255 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → v936915) (E E' : σ → w131897 → ZMod q)
  (p p' : ℝ), w395727 q Z E p → w395727 q Z E' p' → p + p' ≤ 1 / 2 → ∀ α,
  w080701.H (fun ω => E α ω - E' α ω) ≤ Real.binEntropy (p + p') + (p + p') * Real.log q

def w663265 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → v936915) (π : ℝ), w932892 Z Z' π → w932892 Z' Z π

def w527799 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' Z'' : σ → v936915) (π π' : ℝ), w932892 Z Z' π → w932892 Z' Z'' π' → w932892 Z Z'' (π + π')

def w267573 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → v936915) (E : σ → w131897 → ZMod q) (p p' : ℝ),
  w395727 q Z E p → p ≤ p' → w395727 q Z E p'

def w595599 : Prop := ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (q : ℕ) [NeZero q]
  (Z : σ → v936915) (E : σ → w131897 → ZMod q) (p : ℝ), w395727 q Z E p → ∀ e : τ ↪ σ, w395727 q (Z ∘ e) (E ∘ e) p

def w088056 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → v936915) (π : ℝ) (g : w354531),
  (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) → w932892 Z Z' π → w932892 (w060389 g Z) (w060389 g Z') π

def w697519 : Prop := ∀ {σ : Type} (g g' : w354531) (Z : σ → v936915), w060389 (g * g') Z = w060389 g (w060389 g' Z)

def w989950 : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → v936915) (z : σ → ℝ) (π π' : ℝ), w931289 Z z π → π ≤ π' → w931289 Z z π'

def w161026 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → v936915) (z : σ → ℝ) (π : ℝ), w931289 Z z π →
  ∀ (α γ : σ), α ≠ γ → ∀ χ : ℤ, w931289 (w519805 Z α γ 1 χ) z (π + 2 * |(χ : ℝ)| * Real.exp (z γ - z α))

def w667539 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → v936915) (z : σ → ℝ) (π π' : ℝ),
  w931289 Z z π → w931289 Z' z π' → ∃ g : w354531, w932892 (w060389 g Z) Z' (π + π')

def w994447 : Prop :=
  w813899 ∧ w215313 ∧ w495817 ∧ w000614 ∧ w985487 ∧ w811451 ∧ w155230 ∧ w610198 ∧ w633938 ∧ w088056 ∧ w697519 ∧
  w773165 ∧ w475806 ∧ w773895 ∧ w403694 ∧ w635305 ∧ w786550 ∧ w623570 ∧ w048154 ∧ w525532 ∧ w026749 ∧
  w183959 ∧ w167255 ∧ w663265 ∧ w527799 ∧ w267573 ∧ w595599 ∧ w989950 ∧ w161026 ∧ w667539

end w439130.E
