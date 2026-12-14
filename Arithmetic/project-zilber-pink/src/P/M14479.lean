module
public import P.M95510
public import P.M47838

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

section w851305
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem w178017.v753664.w423103 {w : w178017 L} {ω : v052466} {S : ℝ} {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B e : ℝ}
    (h : w.v753664 ω S n a β q B e) (hab : ∀ P ∈ ω.S, a P = b P) : w.v753664 ω S n b β q B e := by
  intro X hX
  obtain ⟨y, f, hy, w029106, hfe, hf⟩ := h X hX
  refine ⟨y, f, hy, w029106, hfe, fun P hP E hE => ?_⟩
  rw [← hab P hP]
  exact hf P hP E hE

theorem w178017.v753664.mono {w : w178017 L} {ω : v052466} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ} (h : w.v753664 ω S n a β q B e)
    (hB : B ≤ B') (he : e ≤ e') : w.v753664 ω S n a β q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, w029106, hfe, hf⟩ := h X hX
  exact ⟨y, f, ⟨hy.fin, hy.mean, hy.range, hy.ht.trans hB⟩, w029106, hfe.trans he, hf⟩

theorem w178017.v753664.w472422 {w : w178017 L} {ω : v052466} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] {B e : ℝ} (h : w.v753664 ω S n a β q B e) (hq : q = q') : w.v753664 ω S n a β q' B e := by
  subst hq
  exact h

end w851305

end w883580.Field.v690086
