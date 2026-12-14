module

public import P.M91504
public import P.M49260
public import P.M44570
public import P.M02751
public import P.M46835
public import P.M42937

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w053634

theorem w189690 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b c : ι → w354910 L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, w131897 → w778835 E.w.D (q i)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.w323743 m (b i) (q i)) → (∀ i, E.w323743 m (c i) (q i)) → (∀ i, E.w328791 m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.v886155 m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) → E.w295295 X →
      w530770 (E.S.v040221 (E.w158919 b q X)) (E.S.v040221 (E.w158919 c q X)) ≤ ∑ i, w850857 m (c i) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := w295242.w443230 (L := L) κ (k + 1)
  obtain ⟨k₂, c₂, h₂⟩ := w295242.w679732 (L := L) κ (k + 1)
  obtain ⟨c₃, h₃⟩ := w295242.w716519 (L := L) κ (k + 1)
  obtain ⟨c₄, h₄⟩ := w295242.w630586 (L := L) κ (k + 1)
  refine ⟨k₂, max (max c₁ c₂) (max c₃ c₄), ?_⟩
  intro E hE ι _ _ m r b c q _ X hι hr hb hc w561876 w910240 htop w513829
  obtain ⟨D, H, hU⟩ := w295242.w945056 E r q X w513829
  have e₁ := h₁ E (hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))) m r b c q X D H hι hr hb hc w910240
    htop hU
  have e₂ := h₂ E (hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))) m r b c q X D H hι hr hb hc w561876
    w910240 htop hU
  have e₃ := h₃ E (hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))) m r b c q X D H hι hr hb hc w910240
    htop hU
  have e₄ := h₄ E (hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))) m r b c q X D H hι hr hb hc w910240
    htop hU
  have w081952 : (0 : ℝ) < E.Z := by linarith [E.w472339]
  have w806963 : (0 : ℝ) < (E.Z ^ k)⁻¹ := inv_pos.2 (pow_pos w081952 k)
  have w222497 : E.Z⁻¹ ≤ 1 / 4 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [E.w472339])
  have w512847 : 4 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    nlinarith
  linarith

end w053634

end w920300.w541013

end
