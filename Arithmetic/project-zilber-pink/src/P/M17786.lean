module
public import P.M20672
public import P.M09873

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w883580.Field.v690086.w993584.w022412.w197633

open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : w178017 L} {c cF : ℕ} {sc : w816080} {g : w566519} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

theorem w894942 (g : w566519) {i₀ i₁ : ℕ} (h : i₁ ≤ g.K) : g.w616240 (g.w771401 i₀ i₁) := by
  classical
  have hind : ∀ {i : ℕ} {μ : ℝ}, μ ∈ g.w158275 i →
      ∀ i', (g.w158275 i').indicator (1 : ℝ → ℝ≥0) μ = if i' = i then 1 else 0 := by
    intro i μ hμ i'
    by_cases hi : i' = i
    · subst hi
      simp [Set.indicator_of_mem hμ]
    · simp only [hi, ↓reduceIte]
      exact Set.indicator_of_notMem
        (fun h' => Set.disjoint_left.mp (w883580.w015655.w706957 g hi) h' hμ) _
  refine ⟨fun m i _ μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · unfold w566519.w771401
    split_ifs
    · rw [Finset.sum_congr rfl (fun i' _ => hind hμ i'), Finset.sum_congr rfl (fun i' _ => hind hμ' i')]
    · rfl
  · unfold w566519.w771401
    split_ifs
    · exact Finset.sum_eq_zero fun i hi =>
        Set.indicator_of_notMem (hμ i (lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 h)) _
    · rfl

theorem w098975 (K : w446630 w c cF sc g w465045 σ p κ) {ν : Type} (w340002 : ν → ℕ) (hQ : ∀ γ, K.w677233 (w340002 γ))
    (pos : κ → ν) (hpos : Function.Injective pos) :
    K.w702867 w340002 (w178017.w140335 pos σ fun α => w564402 g (K.iA α) (w998438 p)) := by
  classical
  have hP : (1 : ℝ) ≤ (w147085 p : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
  have w146387 : (1 : ℝ) ≤ w998438 p := one_le_pow₀ hP
  have w579418 : w849085 sc.n (0 : ℕ → ℝ → ℝ≥0) ∧ g.w616240 (0 : ℕ → ℝ → ℝ≥0) ∧
      ∀ m μ, (0 : ℕ → ℝ → ℝ≥0) m μ ≤ 1 :=
    ⟨⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩,
      ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => zero_le_one⟩
  refine ⟨fun i => ?_, hQ⟩
  rcases i with ⟨x, τ⟩
  simp only [w178017.w140335]
  split_ifs with h
  · by_cases hx : ∃ α, pos α = x
    · obtain ⟨α, rfl⟩ := hx
      rw [hpos.extend_apply]
      obtain ⟨-, ⟨hm, hb, hd, hz⟩, hle, -⟩ := w962778 g (K.iA α) w146387
      exact ⟨⟨hm, hb, hd, fun m hm' => hz m (le_trans sc.w098468 hm')⟩,
        w894942 g (K.w531057 α), hle⟩
    · rw [Function.extend_apply' _ _ _ hx]
      exact w579418
  · exact w579418

end w883580.Field.v690086.w993584.w022412.w197633
