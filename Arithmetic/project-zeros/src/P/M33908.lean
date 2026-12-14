module

public import P.M91504
public import P.M53391
public import P.M86767
public import P.M09036

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem swap (hH : v690086.w416668 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → w263970 L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, w131897 → w778835 E.w.D (q z)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.v524605 m r₁ F → E.v524605 m r₂ F' → E.w431501 (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.v886155 m (r₁ + r₂) Q →
      E.v886155 m (r₁ + r₂) (Q * E.Υ ^ 2) → E.v886155 m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, w668408 E.w E.sc m (q z)) → E.w295295 X →
      E.w039934 F F' t q X ≤
        E.w039934 F F' (Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) q X + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := w089007 hH κ k
  obtain ⟨c₂, h₂⟩ := w590636 hH κ k
  refine ⟨max c₁ c₂, fun E hE => ?_⟩
  intro ι _ _ m r₁ r₂ F F' t x y i j Q q _ X hcard hm1 w677183 hmn hr hF hF' w146135 hxy htx w722735 hle hQ hS1 hS2 w224482
    w255491 hqz w223311 w513829
  have hi : i < r₁ := by
    have h := (hle x).1
    rw [htx] at h
    exact h
  have hj : j < r₂ := by
    have h := (hle x).2
    rw [htx] at h
    exact h
  obtain ⟨τ, j₁, hj₁, w424931⟩ := hF.2.1 i hi
  obtain ⟨τ', j₂, hj₂, w146890⟩ := hF'.2.1 j hj
  by_cases hk : RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ'))
  · exact h₁ E (v364617.mono (le_max_left _ _) hE) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 w677183 hmn hr hF
      hF' w146135 hxy htx w722735 hle hQ hS1 hS2 w224482 w255491 hqz w223311 w513829 hj₁ hj₂ w424931 w146890 hk
  · exact h₂ E (v364617.mono (le_max_right _ _) hE) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 w677183 hmn hr hF
      hF' w146135 hxy htx w722735 hle hQ hS1 hS2 w224482 w255491 hqz w223311 w513829 hj₁ hj₂ w424931 w146890 hk

end w920300.w541013

end
