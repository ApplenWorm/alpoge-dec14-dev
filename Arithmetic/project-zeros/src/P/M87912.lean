module

public import P.M83083
public import P.M06729
public import P.M71071
public import P.M38449
public import P.M68304
public import P.M39989

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w605268 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ F : E.w168529, E.w328791 F.m F.r (E.Z ^ k')⁻¹ (E.w740982 F.v) →
      E.S.b F.B (E.S.v885041 F.w653813) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.v885041 F.w391006) := by
  intro k
  obtain ⟨w456038, c1, h1⟩ := w928397.w176568 hH (k + 2)
  obtain ⟨w475049, c2, h2⟩ := w928397.add hH (k + 2)
  obtain ⟨w303567, w915672, h3⟩ := w928397.w617739 hH (k + 2)
  refine ⟨max w456038 (max w475049 w303567), max c1 (max c2 w915672), ?_⟩
  intro E hE F hF
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w008947 : ∀ {m r : ℕ} {a : w354910 L} {δ δ' : ℝ}, δ ≤ δ' → E.w328791 m r δ a → E.w328791 m r δ' a := by
    intro m r a δ δ' hδ h q q' _ _ X X' e1 e2 w694113 w033666 w574061
    exact (h q q' X X' e1 e2 w694113 w033666 w574061).trans hδ
  have w891789 : ∀ {a b : ℕ}, a ≤ b → (E.Z ^ b)⁻¹ ≤ (E.Z ^ a)⁻¹ := fun hab =>
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) hab)
  obtain ⟨m, C, hC, hCf, w376090⟩ := v349236.w785909.w203786.w727747 F.X
  have e1 := h1 E (hE.mono (le_max_left _ _)) F (w008947 (w891789 (le_max_left _ _)) hF)
  have e2 := h2 E (hE.mono (le_max_of_le_right (le_max_left _ _))) F
    (w008947 (w891789 (le_max_of_le_right (le_max_left _ _))) hF) C hC hCf w376090
  have w694113 := h3 E (hE.mono (le_max_of_le_right (le_max_right _ _))) F
    (w008947 (w891789 (le_max_of_le_right (le_max_right _ _))) hF)
  rw [w928397.v867707 F C hC hCf w376090] at e2
  have hk : 3 * (E.g.β * (E.Z ^ (k + 2))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have hβ := E.g.w751549
    have e : (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ * (E.Z ^ 2)⁻¹ := by
      rw [← mul_inv, ← pow_add]
    have h2' : 3 * (E.Z ^ 2)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      nlinarith
    have w860464 : 0 < E.g.β * (E.Z ^ k)⁻¹ := by positivity
    rw [e]
    calc 3 * (E.g.β * ((E.Z ^ k)⁻¹ * (E.Z ^ 2)⁻¹))
        = 3 * (E.Z ^ 2)⁻¹ * (E.g.β * (E.Z ^ k)⁻¹) := by ring
      _ ≤ 1 * (E.g.β * (E.Z ^ k)⁻¹) := by gcongr
      _ = E.g.β * (E.Z ^ k)⁻¹ := one_mul _
  linarith

end w920300.w541013

end
