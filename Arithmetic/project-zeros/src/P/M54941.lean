module

public import P.M01237
public import P.M85948

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w362694
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w981116 {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] {X : w131897 → A}
    {Y : w131897 → B} {T : w131897 → C} {H : w131897 → D} (h : w369767 fun ω => ((X ω, Y ω, T ω), H ω)) :
    w369767 fun ω => (X ω, Y ω, H ω, T ω) :=
  w063112.w523873 h
    { toFun := fun p => (p.1.1, p.1.2.1, p.2, p.1.2.2)
      invFun := fun p => ((p.1, p.2.1, p.2.2.2), p.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem w802329 {V : Type*} [MetricSpace V] [w903466 V] [v767560 V] (A B F : V) (M δ N : ℝ)
    (hd : dist A B ≤ δ) (hm : |w530770 F B - M| ≤ δ) (hN : w225675 F ≤ N) : w530770 A F ≤ M + δ + N * δ := by
  have h1 := abs_le.1 (w903466.w366186 F A B)
  have h2 := abs_le.1 hm
  have h3 : w225675 F * dist A B ≤ N * δ := mul_le_mul hN hd dist_nonneg ((w903466.w603083 F).trans hN)
  rw [w903466.w044525 A F]
  linarith [h1.2, h2.2]

theorem w922694 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r e : ℕ) (s₀ s₁ : w354910 L) (b : ν → w354910 L)
      (X : w131897 → w778835 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : w131897 → w778835 E.w.D (E.P ^ e))
      (T : ν → w131897 → w778835 E.w.D (E.P ^ e)),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.w323743 m s₀ (E.P ^ e) → E.w323743 m s₀ (E.P ^ e * E.Υ ^ 2) → E.w323743 m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.w323743 m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.w323743 m (b z) (E.P ^ e)) →
      E.w328791 m r (E.Z ^ k')⁻¹ s₀ → E.w328791 m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.w328791 m r (E.Z ^ k')⁻¹ (b z)) →
      E.v886155 m r (E.P ^ e) → E.v886155 m r (E.P ^ e * E.Υ ^ 4) →
      w369767 (fun ω => (X ω, Y ω, fun z => T z ω)) → w225675 (E.S.w664428 X) ^ 2 ≤ E.Z ^ (2 * κ + 8) →
      w530770 (E.S.v040221 (E.ℛ.w293067 s₁ _ (E.w947723 X Y) ⊞₂ E.ℛ.w293067 s₀ _ Y ⊞₂ E.w158919 b (fun _ => E.P ^ e) T)) (E.S.w664428 X) ≤
        w850857 m s₀ + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₁, c₁, h₁⟩ := star (L := L) κ (k + κ + 5)
  refine ⟨k₁, c₁, ?_⟩
  intro E hE ν _ _ m r e s₀ s₁ b X Y T hν hr w795422 hs f₁ f₂ f₃ f₄ fb r₀ r₁ w744003 w395351 w210527 hU hF
  have : NeZero E.P := ⟨E.p.1.P.prop.ne_zero⟩
  obtain ⟨H, hH⟩ := w200861.w009327 (Θ := w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) _ hU
  obtain ⟨hd, hm⟩ := h₁ E hE m r e s₀ s₁ b X Y H T hν hr w795422 hs f₁ f₂ f₃ f₄ fb r₀ r₁ w744003 w395351 w210527
    (w981116 hH)
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have hW : (1 : ℝ) ≤ E.Z ^ (κ + 4) := one_le_pow₀ (by linarith)
  have hN : w225675 (E.S.w664428 X) ≤ E.Z ^ (κ + 4) := by
    have h2 : E.Z ^ (2 * κ + 8) = (E.Z ^ (κ + 4)) ^ 2 := by ring
    rw [h2] at hF
    nlinarith [w903466.w603083 (E.S.w664428 X)]
  have key := w802329 _ _ _ _ _ _ hd hm hN
  have hz : 0 < E.Z ^ k := by positivity
  have w019127 : 0 < E.Z := by linarith
  have hk₁ : E.Z ^ (k + κ + 5) = E.Z ^ k * (E.Z ^ (κ + 4) * E.Z) := by ring
  have w067157 : 1 + E.Z ^ (κ + 4) ≤ E.Z ^ (κ + 4) * E.Z := by nlinarith
  have w740289 : (1 + E.Z ^ (κ + 4)) * (E.Z ^ (k + κ + 5))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [hk₁]
    calc (1 + E.Z ^ (κ + 4)) * (E.Z ^ k * (E.Z ^ (κ + 4) * E.Z))⁻¹
        ≤ (E.Z ^ (κ + 4) * E.Z) * (E.Z ^ k * (E.Z ^ (κ + 4) * E.Z))⁻¹ :=
          mul_le_mul_of_nonneg_right w067157 (by positivity)
      _ = (E.Z ^ k)⁻¹ := by
          have h0 : E.Z ^ (κ + 4) * E.Z ≠ 0 := by positivity
          field_simp
  linarith [key, w740289]

end w920300.w541013.w362694

end
