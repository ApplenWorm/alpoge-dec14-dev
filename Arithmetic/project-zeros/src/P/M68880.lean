module

public import P.M65761
public import P.M09036
public import P.M75265
public import P.M48500
public import P.M48409
public import P.M42036
public import P.M69489

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w789902
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w488326 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → w263970 L) (n m F : ℕ) (Λ : ℝ) (q : ℕ) [NeZero q]
      (X : w131897 → w778835 E.w.D q) (a : ι) (τ : L ≃ₐ[ℚ] L) (i : ℕ), E.w745515 f n m F Λ → f a τ i ≠ 0 →
      w668408 E.w E.sc m q → E.w450967 m (2 * F) q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → w369767 X →
      E.S.b (E.ℛ.w293067 (E.v500975 (w637528 τ i (f a τ i))) q X)
          (E.S.v885041 (E.A • E.ℛ.w293067 (E.w740982 (E.w807316 (E.w784329 (w755153 f) (E.w889942 (τ, i))) F
            (E.w889942 (τ, i)))) q X)) ≤
        E.S.b (E.ℛ.w293067 (E.v500975 (w637528 τ i (f a τ i))) q X)
          (E.S.v885041 (E.A • E.ℛ.w293067 (E.w740982 (E.w409180 (E.w784329 (w755153 f)) F)) q X)) +
          E.g.β * (E.Z ^ k)⁻¹ := by
  classical
  intro k
  obtain ⟨c₁, h₁⟩ := w614937.w227451 hH (2 * k + 6)
  obtain ⟨c₂, h₂⟩ := w920300.w541013.w776504 (L := L)
  refine ⟨max (max c₁ c₂) (2 * k + 9), fun E hE ι _ _ f n m F Λ q _ X a τ i hI w741467 w223311 w930558 w077494 hX => ?_⟩
  have w371426 : E.v364617 c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have w463963 : E.v364617 c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have w530396 : E.v364617 (2 * k + 9) := hE.mono (le_max_right _ _)
  obtain ⟨hsplit, w737560, w736285, w786050, w168374, -⟩ := w614937.w511488 E hI w741467 w223311
  have w577631 : ∀ {b : w354910 L}, E.w323743 m b q → w733139 E.w E.sc E.w229224 E.B m b :=
    fun h => ⟨h.1, h.2.1, E.g, E.w654594, E.w989337, h.2.2.2.1⟩
  have hcR : 2 * k + 9 ≤ E.w229224 := w530396.1
  have w830740 : 1 ≤ E.w229224 := by omega
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w019127 : 0 < E.Z := by linarith
  have w081952 : (1 : ℝ) ≤ E.Z := by linarith
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ w081952 (by omega : 2 * k + 9 ≠ 0)).trans w530396.2.1
  have w857782 : (1 : ℝ) ≤ E.sc.T := w081952.trans hZT
  have w404670 : 0 < E.sc.T := by linarith
  have w991838 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (2 * k + 6))⁻¹ := by
    have he : E.sc.e ≤ (E.sc.T ^ E.w229224)⁻¹ := E.w654594.1.1.1
    have h1 : (E.sc.T ^ E.w229224)⁻¹ ≤ (E.sc.T ^ (2 * k + 8))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by omega))
    have h2 : (E.sc.T ^ (2 * k + 8))⁻¹ * E.sc.T ^ 2 = (E.sc.T ^ (2 * k + 6))⁻¹ := by
      rw [show 2 * k + 8 = (2 * k + 6) + 2 by ring, pow_add]
      field_simp
    have h3 : (E.sc.T ^ (2 * k + 6))⁻¹ ≤ (E.Z ^ (2 * k + 6))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ w019127.le hZT _)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ (2 * k + 8))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (he.trans h1) (by positivity)
      _ = (E.sc.T ^ (2 * k + 6))⁻¹ := h2
      _ ≤ (E.Z ^ (2 * k + 6))⁻¹ := h3
  have hβ : E.Z ^ (2 * k + 6) ≤ E.g.β := by
    have w874779 : E.sc.T ^ E.w229224 ≤ E.g.β := E.w654594.1.2.2.2.1
    calc E.Z ^ (2 * k + 6) ≤ E.sc.T ^ (2 * k + 6) := pow_le_pow_left₀ w019127.le hZT _
      _ ≤ E.sc.T ^ E.w229224 := pow_le_pow_right₀ w857782 (by omega)
      _ ≤ E.g.β := w874779
  have hw := (E.ℛ.w252960 X (w577631 w168374) w223311 hX).v463997
  have hu := (E.ℛ.w252960 X (w577631 w737560) w223311 hX).v463997
  have w573381 := (E.ℛ.w252960 X (w577631 w736285) w223311 hX).v463997
  have hu' := (E.ℛ.w252960 X (w577631 w786050) w223311 hX).v463997
  have w254702 : ∀ {b : w354910 L}, E.w323743 m b q → w225675 (E.ℛ.w293067 b q X) ≤ E.Z := by
    intro b hb
    have h := h₂ E w463963 m q b X hb hX
    have h0 := w903466.w603083 (E.ℛ.w293067 b q X)
    nlinarith
  have w418967 := h₁ E w371426 f n m F Λ q X a τ i hI w741467 w223311 w930558 hX
  have huv := w920300.v476373.w389633 E.ℛ w830740 (w577631 w737560) (w577631 w736285) w223311 w223311 hX hX
  have hwv := w920300.v476373.w389633 E.ℛ w830740 (w577631 w168374) (w577631 w736285) w223311 w223311 hX hX
  have hdist : dist (E.ℛ.w293067 (E.w740982 (E.w807316 (E.w784329 (w755153 f) (E.w889942 (τ, i))) F
      (E.w889942 (τ, i)))) q X ⊞₂ E.ℛ.w293067 (E.w740982 (w614937.w537011 E (E.w784329 (w755153 f)) F
        (E.w889942 (τ, i)))) q X) (E.ℛ.w293067 (E.w740982 (E.w409180 (E.w784329 (w755153 f)) F)) q X) ≤
        E.sc.e * E.sc.T ^ 2 := by
    have hA' := w577631 w786050
    rw [hsplit] at hA' ⊢
    rw [dist_comm]
    exact w920300.v476373.w830214 E.ℛ w830740 (w577631 w737560) (w577631 w736285) hA' w223311 hX
  exact w614937.w343967 E k hw hu w573381 hu' (w254702 w168374) (w254702 w736285) w418967 huv hwv hdist w991838 hβ

end w920300.w541013.w789902

end
