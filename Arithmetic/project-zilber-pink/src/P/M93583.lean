module
public import P.M30483
public import P.M77977

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

namespace w178017
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

theorem w937997.v182645 {sc : w816080} (hω : w.w231743 sc.ω) {ν ν' : Type} [Fintype ν] [DecidableEq ν]
    [Fintype ν'] [DecidableEq ν'] (e : ν ≃ ν') {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (hs : ∀ i, w849085 sc.n (a i)) {V : ν → w131897 → 𝓞 L} {x : w.W.M.F} (h : w.w937997 sc a V x) :
    w.w937997 sc (fun i => a (e.symm i.1, i.2)) (fun β => V (e.symm β)) x := by
  classical
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨h0, h1, v052466.w953472.mono _ h2 le_rfl ?_⟩
  intro P _ hQ E hE
  obtain ⟨w904687, w655835⟩ := hE
  let e' : ν' × (L ≃ₐ[ℚ] L) ≃ ν × (L ≃ₐ[ℚ] L) := Equiv.prodCongr e.symm (Equiv.refl _)
  have w745764 : w369767 fun o k => E (e'.symm k) o := w369767.v182645 (by convert w904687) e'.symm.injective
  have hp' : ∀ α τ', v780494 (fun o => E (e'.symm (α, τ')) o ≠ w.w293067 P sc.n (τ' • V α o)) ≤ sc.τ := by
    intro α τ'
    have := w655835 (e α) τ'
    simpa [e', Equiv.apply_symm_apply] using this
  have hd := hQ (fun k => E (e'.symm k)) ⟨by convert w745764, hp'⟩
  have hb := w883580.w775997.w315236 w.v886128 P sc.n e' hs w745764
  simp only [Equiv.symm_apply_apply] at hb
  have hb' : (w381257 Finset.univ fun i : ν' × (L ≃ₐ[ℚ] L) => w.v886128.v439092 P sc.n (a (e.symm i.1, i.2)) (E i)) =
      w381257 Finset.univ fun k => w.v886128.v439092 P sc.n (a k) (E (e'.symm k)) := hb
  exact (congrArg (dist (w.v040221 P x)) hb').le.trans hd

end w178017

end w883580.Field.v690086
