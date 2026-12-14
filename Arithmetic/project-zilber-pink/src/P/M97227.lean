module
public import P.M91243
public import P.M26888
public import P.M71675
public import P.M70893

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w198344
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure w896872 {w : w178017 L} {c cF : ℕ} {sc : w816080} {g : w566519} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : w446630 w c cF sc g w465045 σ p κ) {ν : Type} [Fintype ν]
    [DecidableEq ν] (w340002 : ν → ℕ) [∀ γ, NeZero (w340002 γ)] (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) {w257478 : ℝ}
    (Λ : w.w889322 sc ν w340002 a w257478) (X : ∀ γ, w131897 → w778835 w.D (w340002 γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω]
    (W : κ → w131897 → w778835 w.D ω) : Prop where
  w884194 : w257478 ≤ (sc.T ^ 5)⁻¹
  w033691 : K.w702867 w340002 a
  card : (Fintype.card ν : ℝ) ≤ w465045 ^ 4
  w297900 : w369767 (fun o γ => X γ o)
  w077418 : w225675 (Λ.v749107 X) ^ 2 ≤ w465045 ^ 6
  inj : Function.Injective pos
  w650407 : w369767 (fun o => ((fun γ => X γ o), (fun α => W α o)))
  dvd : w147085 p ∣ ω
  side : ∀ α, (Fintype.card w.D : ℝ) * ω ≤ sc.τ * w340002 (pos α) / 4

def w747547 (w : w178017 L) (p : v921748 L) {κ : Type} {ω : ℕ} (W : κ → w131897 → w778835 w.D ω)
    (C : (w.A.res p.1.P).M.F) : Prop :=
  ∃ (n : ℕ) (Γ : Fin n → Type) (f : ∀ i, (κ → w778835 w.D ω) → Γ i) (s : Fin n → ℝ≥0),
    C = w381257 Finset.univ fun i => s i • w851296 (w.A.res p.1.P) (fun o => f i fun α => W α o)

end w883580.Field.v690086.w993584.w198344
