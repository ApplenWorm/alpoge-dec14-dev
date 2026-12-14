module
public import P.M95510
public import P.M97616
public import P.M83547
public import P.M55214
import P.M74183

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

namespace w230065

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem w892130 {σ : Type} [Fintype σ] [DecidableEq σ] {w : w178017 L} {ω : v052466} {S : ℝ} {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → w131897 → 𝓞 L} {B e : ℝ} (h : w.w463243 ω S n a V B e)
    (hab : ∀ P ∈ ω.S, a P = b P) : w.w463243 ω S n b V B e := by
  obtain ⟨y, f, hy, hf, hfe, hd⟩ := h
  exact ⟨y, f, hy, hf, hfe, fun P hP E hE => by rw [← hab P hP]; exact hd P hP E hE⟩

theorem w463491 {σ : Type} [Fintype σ] [DecidableEq σ] {w : w178017 L} {ω : v052466} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.v753664 ω S n a β q B e) (hB : B ≤ B') (he : e ≤ e') : w.v753664 ω S n a β q B' e' :=
  fun X hX => (h X hX).mono hB he

theorem w912861 {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {w : w178017 L}
    {ω : v052466} {S : ℝ} {n : ℕ} {β : L ≃ₐ[ℚ] L} (eq : σ ≃ σ') {q : σ' → ℕ} [∀ β, NeZero (q β)] {p : σ → ℕ}
    [∀ α, NeZero (p α)] (hp : ∀ α, p α = q (eq α)) {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} (hst : w263960 ω S n a) (w824370 : ∀ P ∈ ω.S, ∀ α, a P α = a' P (eq α))
    {B e : ℝ} (h : w.v753664 ω S n a β p B e) : w.v753664 ω S n a' β q B e := by
  obtain rfl : p = fun α => q (eq α) := funext hp
  intro X hX
  have hX' : w369767 fun o (α : σ) => X (eq α) o := by
    have := w063112.w523873 hX (Equiv.piCongrLeft (fun β => w778835 w.D (q β)) eq).symm
    convert this using 1
    funext o
    funext α
    simp [Equiv.piCongrLeft_symm_apply]
  have h1 := (h (fun α => X (eq α)) hX').v182645 hst eq
  have key : ∀ β₁ β₂ : σ', β₁ = β₂ → (fun o => w136914 (w.v072991 β) (X β₁ o)) = fun o => w136914 (w.v072991 β) (X β₂ o) := by
    rintro _ _ rfl; rfl
  have e1 : ((fun α o => w136914 (w.v072991 β) (X (eq α) o)) ∘ eq.symm) = fun β' o => w136914 (w.v072991 β) (X β' o) := by
    funext β'
    exact key _ _ (eq.apply_symm_apply β')
  rw [e1] at h1
  refine w892130 h1 fun P hP => ?_
  funext β'
  simp [w824370 P hP]

end w230065

end w883580.Field.v690086
