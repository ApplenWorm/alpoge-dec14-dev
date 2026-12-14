module
public import P.M70871
public import P.M55214

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace w920300.v493898.w435966

open w883580 w883580.Field w883580.Field.v690086 w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem w220493 {w : w178017 L} {ω : v052466} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hst : w263960 ω S n a) (hω : w.w231743 ω) {q : σ → ℕ}
    [∀ α, NeZero (q α)] {X : ∀ α, w131897 → w778835 w.D (q α)} (hX : w369767 fun o α => X α o) {B e : ℝ}
    (h : w.w463243 ω S n a (w620349 w X) B e) : w996518 w ω S n a q B e := by
  intro X' hX'
  have w514117 : w369767 fun o α => X' α o := by convert hX'
  obtain ⟨g, hg⟩ := w369767.conj hX w514117
  have hV : ∀ α : σ × (L ≃ₐ[ℚ] L), Loc (w620349 w X α) := fun α => by
    obtain ⟨I, hI⟩ := Loc.comp hX.1 fun v => v α.1
    exact ⟨I, fun o o' ho => by
      have h' : X α.1 o = X α.1 o' := hI ho
      show α.2 • w136914 (w.v072991 1) (X α.1 o) = α.2 • w136914 (w.v072991 1) (X α.1 o')
      rw [h']⟩
  have key := w178017.w463243.move hst hω hV h g
  have e : w620349 w X' = fun α => w205776 g (w620349 w X α) := by
    funext α
    have hx : X' α.1 = fun o => (w205776 g fun o α => X α o) o α.1 := by rw [hg]
    unfold w620349
    rw [hx]
    rfl
  rw [e]
  convert key

end w920300.v493898.w435966
