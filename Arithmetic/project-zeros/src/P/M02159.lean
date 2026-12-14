module
public import P.M64123
public import P.M00442
public import P.M47142

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w185903
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field w920300.v705012

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w272333 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ c cF : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m r : ℕ) (F : ℕ → w541013.w263970 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r → (r : ℝ) ≤ E.Z ^ 3 →
      E.v524605 m r F → ∀ w823501 : ℕ, cF ≤ w823501 → ∀ (K : w901491 E m r F w823501) (j : Fin 2)
      (A : w131897 → w778835 E.w.D E.top), w369767 A →
      v780494 (fun ω => E.w.w623945 1 A ω ≠
        E.w.w623945 1 (w205776 (K.g j) fun ω => w909024 (E.w.v072991 1) (K.G.M 0) (K.G.w641148 0 ω)) ω) ≤ E.sc.τ / 4 →
      w979548 m (E.v500975 (F r)) (E.v500975 (F r)) - (E.Z ^ k)⁻¹ ≤
        w530770 (E.S.v040221 (w716325 E.ℛ K.G K.C.w740982)) (E.v153280 (E.v500975 (F r)) E.top A) := by
  intro k
  obtain ⟨c₁, f₁, h₁⟩ := w331343.w337444 hH k
  obtain ⟨c₂, f₂, h₂⟩ := w331343.w506257 hH k
  obtain ⟨c₃, f₃, h₃⟩ := w331343.w914467 hH k
  refine ⟨max c₁ (max c₂ c₃), max f₁ (max f₂ f₃), ?_⟩
  intro E hE m r F hm w677183 hmn hr w449104 hF w823501 hcF K j A hA hpr
  have e₁ := h₁ E (hE.mono (le_max_left _ _)) m r F hm w677183 hmn hr w449104 hF w823501
    (le_trans (le_max_left _ _) hcF) K j A hA hpr
  have e₂ := h₂ E (hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))) m r F hm w677183 hmn hr w449104 hF w823501
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hcF) K j
  have e₃ := h₃ E (hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))) m r F hm w677183 hmn hr w449104 hF w823501
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hcF) K j
  linarith

end w920300.w185903

end
