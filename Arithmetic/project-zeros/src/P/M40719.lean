module

public import P.M57794
public import P.M26859
public import P.M56562
public import P.M72056

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace w920300.v493898.w704916

open w357961 w883580 w883580.Field w903466
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w644881 {k : ℕ} (z : Fin k → h.W.M.F) (hf : ∀ v, h.w152852 (z v)) (b : ℕ) : h.W.v968609 (v515891 h z b) :=
  w222217.w158285 h.toExt _ fun p => (hf p.1).2 _

theorem w509369 {k : ℕ} (E : h.w555175 k) (z : Fin k → h.W.M.F) (hf : ∀ v, h.w152852 (z v)) (b : ℕ) :
    h.W.v968609 (w528054 h E z b) :=
  v747052.v968609.comap _ (v747052.v968609.comap _ (w644881 h z hf b))

theorem w815381 {k : ℕ} (E : h.w555175 k) (h₀ : E.w932892 (0, 1)) (u : Fin k → h.W.M.F) (b : ℕ)
    (hu : ∀ v, w904492.w327685 (u v) b) (hf : ∀ v, h.w152852 (u v)) :
    v231836 h E u (2 * b) = v231836 h E u b := by
  obtain ⟨w878314, hV⟩ := w855045.w910227 h u b hu
  obtain ⟨w035463, hG⟩ := w855045.w697677 h E h₀ u b hu
  have w220070 := w644881 h u hf b
  have w289551 := w509369 h E u hf b
  unfold v231836
  rw [hV, hG, h.w756016 w878314 _ (v747052.v968609.w530411 (v747052.v968609.bot _) (v747052.v968609.w530411 w220070 (v747052.v968609.top _))),
    h.w756016 w035463 _ (v747052.v968609.w530411 (v747052.v968609.top _) (v747052.v968609.w530411 w289551 (v747052.v968609.bot _))),
    h.w280171 _ _ (v747052.v968609.bot _) (v747052.v968609.w530411 w220070 (v747052.v968609.top _)), h.w280171 _ _ w220070 (v747052.v968609.top _),
    h.w280171 _ _ (v747052.v968609.top _) (v747052.v968609.w530411 w289551 (v747052.v968609.bot _)), h.w280171 _ _ w289551 (v747052.v968609.bot _)]
  simp only [h.w415814, h.w896942]
  ring

end w920300.v493898.w704916
