module
public import P.M70818
public import P.M76719
public import P.M52273
public import P.M10356
public import P.M58996

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

namespace w178017
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

theorem w851305.w124723 {ω : v052466} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (w350689 : ∀ m μ, a m μ ≤ 1)
    {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {X : w131897 → w778835 w.D q} {x : w.W.M.F} {e τ τ' ε T : ℝ}
    (h : w.w851305 ω n a β X x e τ ε)
    (hex : ∀ P ∈ ω.S, ∃ E : w131897 → ZMod ((P : ℕ) ^ n), w.w625872 P n τ E (w.w623945 β X))
    (hT : ∀ P ∈ ω.S, n * Real.log P ≤ T) (hτ : τ + τ' ≤ 1 / 2) :
    w.w851305 ω n a β X x (e + 4 * w176568 (τ + τ') T) τ' ε := by
  unfold w178017.w851305 at h ⊢
  refine v052466.w953472.mono ω h le_rfl fun P hP hQ E' w745764 => ?_
  obtain ⟨E, hE⟩ := hex P hP
  have hd := w.v886128.w358116 P ha w350689 hE.w405995 w745764.w405995 (hE.w652197 w745764) hτ (hT P hP)
  calc dist (w.v040221 P x) (w.v886128.v439092 P n a E')
      ≤ dist (w.v040221 P x) (w.v886128.v439092 P n a E) + dist (w.v886128.v439092 P n a E) (w.v886128.v439092 P n a E') :=
        dist_triangle _ _ _
    _ ≤ e + 4 * w176568 (τ + τ') T := add_le_add (hQ E hE) hd

end w178017

end w883580.Field.v690086
