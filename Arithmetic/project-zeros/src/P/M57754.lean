module

public import P.M69258
public import P.M94944
import P.M30734

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w595988
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w663423 {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] {a : w131897 → Γ} {b : w131897 → Δ}
    {c : w131897 → Θ} (h : w369767 fun ω => (a ω, b ω, c ω)) : w369767 (v908891 b a) := by
  let e : Γ × Δ × Θ ≃ (Δ × Γ) × Θ :=
    { toFun := fun p => ((p.2.1, p.1), p.2.2)
      invFun := fun q => (q.1.2, q.1.1, q.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h2 : w369767 (v908891 (v908891 b a) c) := w352282.w879404 h e.bijective
  exact w369767.v206528 h2

theorem w196757 {E : w541013 L} {m r : ℕ} {δ δ' : ℝ} {a : w354910 L} (h : E.w328791 m r δ a) (hδ : δ ≤ δ') :
    E.w328791 m r δ' a := by
  intro q q' _ _ X X' hs hs' hX hX' hp
  exact (h q q' X X' hs hs' hX hX' hp).trans hδ

theorem w228274 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ F : E.w168529, E.w328791 F.m F.r (E.Z ^ k')⁻¹ (E.w740982 F.v) →
      E.S.b (F.w017481 ⊞₂ w851296 E.w.W F.X.V) (E.S.v885041 F.w391006) - F.σ 0 * H F.X.V - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b F.w017481 (E.S.v885041 F.w391006) := by
  intro k
  obtain ⟨k₁, c₁, h₁⟩ := w904450.v479243 hH k
  obtain ⟨k₂, c₂, h₂⟩ := w904450.v089797 hH k
  refine ⟨max k₁ k₂, max c₁ c₂, fun E hE F hR => ?_⟩
  have w512847 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w253622 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos w512847
  have hR₁ : E.w328791 F.m F.r (E.Z ^ k₁)⁻¹ (E.w740982 F.v) :=
    w196757 hR (inv_anti₀ (pow_pos w253622 _) (pow_le_pow_right₀ w512847 (le_max_left _ _)))
  have hR₂ : E.w328791 F.m F.r (E.Z ^ k₂)⁻¹ (E.w740982 F.v) :=
    w196757 hR (inv_anti₀ (pow_pos w253622 _) (pow_le_pow_right₀ w512847 (le_max_right _ _)))
  have hU : w369767 (v908891 F.X.V F.X.w110366) := w663423 F.X.w405995
  obtain ⟨u', hp, w339905, hfix, w028350⟩ := w920300.w379801.w763920 (h := E.w.tov166225) hU 1
  rw [one_smul] at w339905 hfix w028350
  have a := h₁ E (hE.mono (le_max_left _ _)) F hR₁ u' hp w339905 hfix w028350
  have b := h₂ E (hE.mono (le_max_right _ _)) F hR₂ u' hp w339905 hfix w028350
  linarith

end w920300.w541013.w595988

end
