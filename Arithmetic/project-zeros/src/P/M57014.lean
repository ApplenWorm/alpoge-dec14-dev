module
public import P.M42866
public import P.M22994
public import P.M97659

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w975569
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem norm : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w958371, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ (a₀ a₁ : w354910 L), w354910.w662836 E.g F.m a₀ → w354910.w662836 E.g F.m a₁ →
      (∀ τ j μ, a₀ τ j μ ≤ F.s τ j μ) → (∀ τ j μ, a₁ τ j μ ≤ F.s τ j μ) →
      w225675 (E.S.v040221 (E.ℛ.w293067 a₀ F.q F.X ⊞₂ w381257 Finset.univ fun k => E.ℛ.w293067 a₁ F.q₁ (F.w220291 k))) ≤
        E.Z ^ (κ + 3) := by
  intro κ
  obtain ⟨c₁, h₁⟩ := w184827.w798295 (L := L)
  obtain ⟨c₂, h₂⟩ := w184827.w850578 (L := L)
  obtain ⟨c₃, h₃⟩ := w641658 (L := L)
  refine ⟨c₁ + c₂ + c₃, fun E hE F hM a₀ a₁ ha₀ ha₁ _ _ => ?_⟩
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have hT : (E.sc.T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [E.sc.w487912])
  have hi : ∀ (a : w354910 L) (q : ℕ) [NeZero q] (X : w131897 → w778835 E.w.D q), E.w323743 F.m a q → w369767 X →
      w225675 (E.ℛ.w293067 a q X) ≤ 2 * E.Z ^ 2 := by
    intro a q _ X ha hX
    rw [← w920300.w379801.w704844.w659298 E.S]
    have hsq := h₁ E (hE.mono (by omega)) F.m q a X ha hX
    have hg := h₂ E (hE.mono (by omega)) F.m a ha.2.2.2.1 ha.2.2.1
    have h0 := w603083 (E.v153280 a q X)
    have w019326 : E.Z ^ 3 + 1 ≤ (2 * E.Z ^ 2) ^ 2 := by nlinarith
    nlinarith
  have w604799 := (h₃ E (hE.mono (by omega)) F).1 F.y (by simp) F.q₁ (by simp)
  have hU := w180326 F
  have hx := hi a₀ F.q F.X ⟨F.w562341, F.m_le_n, F.w032480, ha₀, F.adm⟩ hU.1
  have hk : ∀ k, w225675 (E.ℛ.w293067 a₁ F.q₁ (F.w220291 k)) ≤ 2 * E.Z ^ 2 := fun k =>
    hi a₁ F.q₁ (F.w220291 k) ⟨F.w562341, F.m_le_n, F.w032480, ha₁, w604799.2.2.2.2⟩
      (w303156.w486429 E hU.2.1 k)
  rw [w920300.w379801.w704844.w659298 E.S]
  have h1 := w883580.w175431.w156876 (E.ℛ.w293067 a₀ F.q F.X) (w381257 Finset.univ fun k => E.ℛ.w293067 a₁ F.q₁ (F.w220291 k))
  have h2 := (w139210.w870740 Finset.univ fun k => E.ℛ.w293067 a₁ F.q₁ (F.w220291 k)).trans
    (Finset.sum_le_card_nsmul _ _ _ fun k _ => hk k)
  rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at h2
  have w806963 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
  have hQ : (0 : ℝ) ≤ E.Z ^ 2 := by positivity
  have e1 : (F.M : ℝ) * (2 * E.Z ^ 2) ≤ E.Z ^ κ * (2 * E.Z ^ 2) :=
    mul_le_mul_of_nonneg_right hM (by positivity)
  have e2 : 2 * E.Z ^ 2 ≤ E.Z ^ κ * (2 * E.Z ^ 2) := le_mul_of_one_le_left (by positivity) w806963
  have w694113 : E.Z ^ κ * (4 * E.Z ^ 2) ≤ E.Z ^ κ * E.Z ^ 2 * E.Z := by
    have : 0 ≤ E.Z ^ κ * E.Z ^ 2 := by positivity
    nlinarith
  have w033666 : E.Z ^ (κ + 3) = E.Z ^ κ * E.Z ^ 2 * E.Z := by ring
  rw [w033666]
  linarith

end w920300.w541013.w975569

end
