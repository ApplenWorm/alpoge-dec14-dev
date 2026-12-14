module
public import P.M67883

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w220813
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem w373553 {g : w566519} {i j : ℕ} (h : i < j) {μ : ℝ} (hi : μ ∈ g.w158275 i)
    (hj : μ ∈ g.w158275 j) : False := by
  simp only [w566519.w158275, Set.mem_Ioc] at hi hj
  have hij : (i : ℝ) + 1 ≤ j := by
    have := Nat.succ_le_of_lt h
    exact_mod_cast this
  have h1 : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η := mul_le_mul_of_nonneg_right hij g.w890138.le
  have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) g.w751549.le
  linarith [hi.2, hj.1]

private theorem w347171 {g : w566519} (T : ℝ) {a : ℕ → ℝ → ℝ≥0} (h : g.w616240 a) :
    (w477810 g T).w616240 a := by
  obtain ⟨h1, h2⟩ := h
  have hz : ∀ m μ i, g.K ≤ i → μ ∈ g.w158275 i → a m μ = 0 := by
    intro m μ i hi hμ
    refine h2 m μ fun j hj w257032 => ?_
    exact w373553 (lt_of_lt_of_le hj hi) w257032 hμ
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => h2 m μ fun i hi => hμ i ?_⟩
  · by_cases hK : i < g.K
    · exact h1 m i hK μ hμ μ' hμ'
    · rw [hz m μ i (not_lt.mp hK) hμ, hz m μ' i (not_lt.mp hK) hμ']
  · exact lt_of_lt_of_le hi (Nat.le_add_right _ _)

theorem w397675 (g : w566519) (T : ℝ) (σ : L ≃ₐ[ℚ] L) (n : ℕ) (hn : 1 ≤ n) (κ : Type) (Ps : Finset (v921748 L))
    (iA w563421 : κ → ℕ) (S : κ → v088177 g) (w535351 : ∀ α i, (S α).f i ≤ n)
    (hbelow : ∀ α i, iA α ≤ i → (S α).f i = 0) (i : w820567 κ Ps n × (L ≃ₐ[ℚ] L)) :
    w849085 n (w652656 g σ n iA w563421 S i) ∧ (w477810 g T).w616240 (w652656 g σ n iA w563421 S i) ∧
      ∀ m μ, w652656 g σ n iA w563421 S i m μ ≤ 1 := by
  have hgen : ∀ w681938 : v088177 g, (∀ k, w681938.f k ≤ n) →
      w849085 n w681938.w321324 ∧ (w477810 g T).w616240 w681938.w321324 ∧ ∀ m μ, w681938.w321324 m μ ≤ 1 :=
    fun w681938 h => ⟨w681938.w984150 h, w347171 T w681938.w744601, w681938.w269961⟩
  obtain ⟨γ, τ'⟩ := i
  cases γ with
  | inl α =>
    simp only [w652656]
    refine hgen _ fun k => ?_
    simp only [w148808, w566519.w368565]
    have h1 := w535351 α k
    rcases Nat.lt_or_ge k (iA α) with hk | hk
    · split_ifs <;> omega
    · have h2 := hbelow α k hk
      split_ifs <;> omega
  | inr x =>
    by_cases hσ : σ = 1
    · simp only [w652656, if_pos hσ]
      refine ⟨⟨fun _ => ?_, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩,
        ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => zero_le_one⟩
      exact measurable_const
    · simp only [w652656, if_neg hσ]
      refine hgen _ fun k => ?_
      obtain ⟨h1, h2, h3⟩ := w305737 g hσ n (iA x.2.1) (w563421 x.2.1) (w740515 g (iA x.2.1) (w147085 x.1.1))
        (S x.2.1) (w535351 x.2.1) (x.2.2.1 + 1) k
      by_cases e1 : τ' = σ
      · rw [e1]; exact h1
      · by_cases e2 : τ' = 1
        · rw [e2]; exact h2.trans hn
        · rw [h3 τ' e2 e1]; exact Nat.zero_le n

end w883580.Field.v690086.w993584.w220813
