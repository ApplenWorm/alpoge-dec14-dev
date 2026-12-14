module

public import P.M91504
public import P.M85948
public import P.M06873
public import P.M48238
public import P.M63595
public import P.M85288

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w759700
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w169987 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r e : ℕ) (s₀ s₁ : w354910 L) (b : ι → w354910 L)
      (X : w131897 → w778835 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : w131897 → w778835 E.w.D (E.P ^ e))
      (H : w131897 → w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → w131897 → w778835 E.w.D (E.P ^ e)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.w323743 m s₀ (E.P ^ e) → E.w323743 m s₀ (E.P ^ e * E.Υ ^ 2) → E.w323743 m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.w323743 m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.w323743 m (b z) (E.P ^ e)) →
      E.w328791 m r (E.Z ^ k')⁻¹ s₀ → E.w328791 m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.w328791 m r (E.Z ^ k')⁻¹ (b z)) →
      E.v886155 m r (E.P ^ e) → E.v886155 m r (E.P ^ e * E.Υ ^ 4) →
      w369767 (fun ω => (X ω, Y ω, H ω, fun z => T z ω)) →
      dist (E.S.v040221 (E.ℛ.w293067 s₁ _ (E.w947723 X Y) ⊞₂ E.ℛ.w293067 s₀ _ Y ⊞₂ E.w158919 b (fun _ => E.P ^ e) T))
          (E.S.v040221 (E.ℛ.w293067 s₁ _ (E.w947723 (E.w302592 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂ E.ℛ.w293067 s₀ _ X ⊞₂
        E.w158919 b (fun _ => E.P ^ e) T)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨w456038, c1, h1⟩ := w200861.w996010 (L := L) κ (k + 1)
  obtain ⟨w475049, c2, h2⟩ := w200861.w254404 (L := L) κ (k + 1)
  obtain ⟨w303567, w915672, h3⟩ := w200861.w788179 (L := L) κ (k + 1)
  obtain ⟨w824431, w905775, h4⟩ := w200861.w375852 (L := L) κ (k + 1)
  refine ⟨max (max w456038 w475049) (max w303567 w824431), max (max c1 c2) (max w915672 w905775), ?_⟩
  intro E hE ι _ _ m r e s₀ s₁ b X Y H T hι hr w795422 hs w029106 w260546 hf1 w092974 hfb w221876 hR1 hRb hS hS' hU
  have w019127 : 0 < E.Z := by linarith [E.w472339]
  have w081952 : (1 : ℝ) ≤ E.Z := by linarith [E.w472339]
  have w528665 : ∀ {j : ℕ}, j ≤ max (max w456038 w475049) (max w303567 w824431) → ∀ {a : w354910 L},
      E.w328791 m r (E.Z ^ (max (max w456038 w475049) (max w303567 w824431)))⁻¹ a → E.w328791 m r (E.Z ^ j)⁻¹ a :=
    fun hj _ ha => w541013.w328791.mono le_rfl le_rfl
      (inv_anti₀ (pow_pos w019127 _) (pow_le_pow_right₀ w081952 hj)) ha
  obtain ⟨H', hU'⟩ := w200861.w009327 (Θ := w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) _ hU
  have e1 := h1 E (hE.mono (by simp)) m r e s₀ s₁ b X Y H H' T hι hr w795422 hs w029106 w260546 hf1 w092974 hfb (w528665 (by simp) w221876) (w528665 (by simp) hR1)
    (fun z => w528665 (by simp) (hRb z)) hS hS' hU'
  have e2 := h2 E (hE.mono (by simp)) m r e s₀ s₁ b X Y H H' T hι hr w795422 hs w029106 w260546 hf1 w092974 hfb (w528665 (by simp) w221876) (w528665 (by simp) hR1)
    (fun z => w528665 (by simp) (hRb z)) hS hS' hU'
  have w694113 := h3 E (hE.mono (by simp)) m r e s₀ s₁ b X Y H H' T hι hr w795422 hs w029106 w260546 hf1 w092974 hfb (w528665 (by simp) w221876) (w528665 (by simp) hR1)
    (fun z => w528665 (by simp) (hRb z)) hS hS' hU'
  have w033666 := h4 E (hE.mono (by simp)) m r e s₀ s₁ b X Y H H' T hι hr w795422 hs w029106 w260546 hf1 w092974 hfb (w528665 (by simp) w221876) (w528665 (by simp) hR1)
    (fun z => w528665 (by simp) (hRb z)) hS hS' hU'
  have w806963 : 4 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    have h4 : 4 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one w019127]
      linarith [E.w472339]
    have hk : 0 ≤ (E.Z ^ k)⁻¹ := inv_nonneg.mpr (pow_nonneg w019127.le _)
    nlinarith
  have t1 := (dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add e1 e2) w694113)
  have t2 := (dist_triangle _ _ _).trans (add_le_add t1 w033666)
  refine t2.trans ?_
  linarith

end w920300.w541013.w759700

end
