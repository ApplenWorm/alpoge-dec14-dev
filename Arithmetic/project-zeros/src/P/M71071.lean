module
public import P.M13559
public import P.M45790
public import P.M38298

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w928397
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem add (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ F : E.w168529, E.w328791 F.m F.r (E.Z ^ k')⁻¹ (E.w740982 F.v) →
      ∀ {m : ℕ} (C : w131897 → Fin m), w369767 (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      w704569 C (fun ω => (F.X.V ω, F.X.A ω)) →
      w704569 (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      E.S.b F.B (E.S.v885041 (w321216 F)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.v885041 (w321216 F ⊞₂ w883766 F C)) := by
  intro k
  obtain ⟨w456038, c1, h1⟩ := w907917.w964603 hH (k + 1)
  obtain ⟨w475049, c2, h2⟩ := w907917.w968290 hH (k + 1)
  refine ⟨max w456038 w475049, max c1 c2, ?_⟩
  intro E hE F hF m C hC hCf w376090
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w008947 : ∀ {m r : ℕ} {a : w354910 L} {δ δ' : ℝ}, δ ≤ δ' → E.w328791 m r δ a → E.w328791 m r δ' a := by
    intro m r a δ δ' hδ h q q' _ _ X X' e1 e2 w694113 w033666 w574061
    exact (h q q' X X' e1 e2 w694113 w033666 w574061).trans hδ
  have w891789 : ∀ {a b : ℕ}, a ≤ b → (E.Z ^ b)⁻¹ ≤ (E.Z ^ a)⁻¹ := fun hab =>
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) hab)
  have e1 := h1 E (hE.mono (le_max_left _ _)) F (w008947 (w891789 (le_max_left _ _)) hF) C hC hCf w376090
  have e2 := h2 E (hE.mono (le_max_right _ _)) F (w008947 (w891789 (le_max_right _ _)) hF) C hC hCf w376090
  have hk : 2 * (E.g.β * (E.Z ^ (k + 1))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have hβ := E.g.w751549
    have e : (E.Z ^ (k + 1))⁻¹ = (E.Z ^ k)⁻¹ * E.Z⁻¹ := by
      rw [← mul_inv, ← pow_succ]
    have h2' : 2 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      linarith
    have w860464 : 0 < E.g.β * (E.Z ^ k)⁻¹ := by positivity
    rw [e]
    calc 2 * (E.g.β * ((E.Z ^ k)⁻¹ * E.Z⁻¹))
        = 2 * E.Z⁻¹ * (E.g.β * (E.Z ^ k)⁻¹) := by ring
      _ ≤ 1 * (E.g.β * (E.Z ^ k)⁻¹) := by gcongr
      _ = E.g.β * (E.Z ^ k)⁻¹ := one_mul _
  linarith

end w920300.w541013.w928397

end
