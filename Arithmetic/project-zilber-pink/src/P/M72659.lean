module
public import P.M64671
public import P.M34956
import P.M87313

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace w883580.Field.v690086.w651274
open w357961 w357961.w080701 w903466 w904492 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def w380278 {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁] (A₀ : Finset (σ₀ ⊕ σ₁)) (j : σ₁) (w501155 : L ≃ₐ[ℚ] L) :
    Finset (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) :=
  (A₀.image some) ×ˢ Finset.univ ∪ (Finset.univ.filter (· ≠ w501155)).image fun τ'' => (some (.inr j), τ'')

open Classical in
theorem w942944 (hW : w356041) {p n : ℕ} [Fact p.Prime] {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁]
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (j : σ₁) (w501155 : L ≃ₐ[ℚ] L)
    (hb : ∀ α, w849085 n (b α)) (hs : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hle : ∀ m μ, b (some (.inr j), w501155) m μ ≤ b (none, w501155) m μ) (A₀ : Finset (σ₀ ⊕ σ₁))
    (w257781 : .inr j ∉ A₀) {t : ℝ} (ht : 0 ≤ t) :
    w617411 p n b (none, w501155) (some (.inr j), w501155) (w380278 A₀ j w501155) t.toNNReal = w609311 n b j w501155 A₀ t := by
  have hz : ∀ α m μ, μ ∉ Set.Ioo (1 : ℝ) p → b α m μ = 0 := fun α m μ hμ => by
    by_contra h
    exact hμ (hs α m μ h)
  have w749115 : ∀ α, Cone.v296260 p n (b α) = w604244 n (b α) := by
    intro α
    unfold Cone.v296260 w604244
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [w883580.w011679 hW (hs α m), w357961.w560388.w254600, w883580.w899321]
    refine w883580.w223508 fun μ hμ => ?_
    simp [hz α m μ hμ]
  have w589142 : ∀ m, w357961.w560388.w025060 p (w883580.v036057 p fun μ => b (none, w501155) m μ - b (some (.inr j), w501155) m μ)
      (w883580.v036057 p fun μ => min t.toNNReal μ.toNNReal) =
      ∫ μ in Set.Ioi (0 : ℝ), ((b (none, w501155) m μ : ℝ) - b (some (.inr j), w501155) m μ) * min t μ / μ := by
    intro m
    rw [w357961.w560388.w025060, w883580.w899321, w883580.w223508]
    · refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun μ hμ0 => ?_
      by_cases hμ : μ ∈ Set.Ioo (1 : ℝ) p
      · simp only [w883580.v036057, hW.1 p, Set.indicator_of_mem hμ]
        rw [NNReal.coe_sub (hle m μ), NNReal.coe_min, Real.coe_toNNReal _ ht,
          Real.coe_toNNReal _ (Set.mem_Ioi.1 hμ0).le]
      · simp [hz _ m μ hμ, w883580.v036057, hW.1 p, Set.indicator_of_notMem hμ]
    · intro μ hμ
      simp [w883580.v036057, hW.1 p, Set.indicator_of_notMem hμ]
  have hA : ∑ α ∈ w380278 A₀ j w501155, Cone.v296260 p n (b α) =
      ∑ γ ∈ A₀, ∑ τ' : L ≃ₐ[ℚ] L, w604244 n (b (some γ, τ')) +
        ∑ τ'' ∈ Finset.univ.filter (· ≠ w501155), w604244 n (b (some (.inr j), τ'')) := by
    unfold w380278
    rw [Finset.sum_union]
    · rw [Finset.sum_product, Finset.sum_image, Finset.sum_image]
      · congr 1
        · exact Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun τ _ => w749115 _
        · exact Finset.sum_congr rfl fun τ _ => w749115 _
      all_goals
        intro x _ y _ h
        simpa using h
    · rw [Finset.disjoint_left]
      intro a h1 h2
      simp only [Finset.mem_product, Finset.mem_image] at h1 h2
      obtain ⟨⟨γ, w380507, hγ⟩, -⟩ := h1
      obtain ⟨τ'', -, h⟩ := h2
      subst h
      simp only [Option.some.injEq] at hγ
      subst hγ
      exact w257781 w380507
  have hsplit : ∑ τ' : L ≃ₐ[ℚ] L, w604244 n (b (some (.inr j), τ')) =
      w604244 n (b (some (.inr j), w501155)) +
        ∑ τ'' ∈ Finset.univ.filter (· ≠ w501155), w604244 n (b (some (.inr j), τ'')) := by
    have hf : Finset.univ.filter (· ≠ w501155) = Finset.univ.erase w501155 := by
      ext
      simp
    rw [hf]
    exact (Finset.add_sum_erase _ (fun τ => w604244 n (b (some (.inr j), τ))) (Finset.mem_univ w501155)).symm
  unfold w617411 w609311
  rw [Real.coe_toNNReal _ ht, hA, w749115, hsplit]
  rw [Finset.sum_congr rfl fun m _ => w589142 m]
  ring

end w883580.Field.v690086.w651274
