module
public import P.M42866
public import P.M15341
public import P.M81920
public import P.M35023
public import P.M57014

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w975569.w595755 (E : w541013 L) (k κ' : ℕ) :
    (E.Z ^ (k + 1))⁻¹ + E.Z ^ κ' * (E.Z ^ (k + κ' + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w019127 : (0 : ℝ) < E.Z := by linarith
  have h1 : E.Z ^ κ' * (E.Z ^ (k + κ' + 1))⁻¹ = (E.Z ^ (k + 1))⁻¹ := by
    rw [show k + κ' + 1 = κ' + (k + 1) by omega, pow_add, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_pos w019127 κ').ne', one_mul]
  have h2 : (E.Z ^ (k + 1))⁻¹ = (E.Z ^ k)⁻¹ * E.Z⁻¹ := by rw [pow_succ, mul_inv]
  have h3 : E.Z⁻¹ ≤ 1 / 100 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) w512847
  have he : 0 < (E.Z ^ k)⁻¹ := inv_pos.mpr (pow_pos w019127 k)
  rw [h1, h2]
  nlinarith

theorem w456024 (hH : v690086.w416668 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w958371, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ (a₀ a₁ : w354910 L) (w : Fin F.M → ℝ≥0), w354910.w662836 E.g F.m a₀ → w354910.w662836 E.g F.m a₁ →
      (∀ τ j μ, a₀ τ j μ ≤ F.s τ j μ) → (∀ τ j μ, a₁ τ j μ ≤ F.s τ j μ) → w ≤ 1 →
      w530770 (E.S.v040221 (E.ℛ.w293067 a₀ F.q F.X ⊞₂ w381257 Finset.univ fun k => E.ℛ.w293067 a₁ F.q₁ (F.w220291 k)))
        (E.S.v040221 (F.w351293 w)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨w908345, hT⟩ := w975569.top (L := L)
  obtain ⟨cN, hN⟩ := w975569.norm (L := L) κ
  obtain ⟨w752463, hO⟩ := w975569.w775305 hH κ (k + 1)
  obtain ⟨w930378, hD⟩ := w975569.w305471 hH κ (k + (κ + 3) + 1)
  refine ⟨w908345 + cN + w752463 + w930378, fun E hE F hM a₀ a₁ w ha₀ ha₁ hs₀ hs₁ hw => ?_⟩
  have w034648 : ∀ c', c' ≤ w908345 + cN + w752463 + w930378 → E.v364617 c' := fun _ h => hE.mono h
  obtain ⟨W, w527015, w615213, w536337⟩ := hT E (w034648 w908345 (by omega)) F
  have h1 := hO E (w034648 w752463 (by omega)) F hM W w527015 w615213 a₀ a₁ w ha₀ ha₁ hs₀ hs₁ hw
  have h2 := hD E (w034648 w930378 (by omega)) F hM W w527015 w536337 w hw
  have h3 := hN E (w034648 cN (by omega)) F hM a₀ a₁ ha₀ ha₁ hs₀ hs₁
  have h4 := (abs_le.1 (w903466.w366186
    (E.S.v040221 (E.ℛ.w293067 a₀ F.q F.X ⊞₂ w381257 Finset.univ fun k => E.ℛ.w293067 a₁ F.q₁ (F.w220291 k)))
    (E.S.v040221 (F.w351293 w))
    (E.S.v040221 (E.w158919 (fun i : Option (Fin F.M) => i.elim 0 fun j => w j • F.c) (fun _ => E.top) W)))).2
  have h5 := mul_le_mul h3 h2 dist_nonneg (pow_nonneg (le_trans (by norm_num) E.w472339) _)
  have w911673 := w975569.w595755 E k (κ + 3)
  linarith

end w920300.w541013

end
