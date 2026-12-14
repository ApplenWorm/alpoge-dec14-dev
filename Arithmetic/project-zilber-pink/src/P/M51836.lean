module
public import P.M31239
public import P.M63405
public import P.M48181
public import P.M83284

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone.w307353
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {A C : ℕ → ℝ → ℝ≥0} {ι : Type} [Fintype ι]

theorem w589730 (hW : w356041) {f g h : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hh : Measurable h) {w439279 w269095 w260298 : ℝ} (hbf : ∀ μ ∈ v383305 p, (f μ : ℝ) ≤ w439279) (hbg : ∀ μ ∈ v383305 p, (g μ : ℝ) ≤ w269095)
    (w514821 : ∀ μ, (h μ : ℝ) ≤ w260298) :
    w025060 p (w883580.v036057 p (f + g)) h = w025060 p (w883580.v036057 p f) h + w025060 p (w883580.v036057 p g) h := by
  have w196553 : MeasurableSet (v383305 p) := by
    rw [hW.1 p]
    exact measurableSet_Ioo
  have hint : ∀ {u : ℝ → ℝ≥0} {w496364 : ℝ}, Measurable u → (∀ μ ∈ v383305 p, (u μ : ℝ) ≤ w496364) →
      Integrable (fun μ => (w883580.v036057 p u μ : ℝ) * h μ) (w099946 p) := by
    intro u w496364 hu hbu
    refine w814450 ((hu.indicator w196553).coe_nnreal_real.mul hh.coe_nnreal_real) (max w496364 0 * w260298)
      fun μ => ?_
    rw [abs_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))]
    have h1 : (w883580.v036057 p u μ : ℝ) ≤ max w496364 0 := by
      by_cases hμ : μ ∈ v383305 p
      · simp only [w883580.v036057, Set.indicator_of_mem hμ]
        exact (hbu μ hμ).trans (le_max_left _ _)
      · simp only [w883580.v036057, Set.indicator_of_notMem hμ, NNReal.coe_zero]
        exact le_max_right _ _
    exact mul_le_mul h1 (w514821 μ) (NNReal.coe_nonneg _) (le_max_right _ _)
  have w469651 : w883580.v036057 p (f + g) = w883580.v036057 p f + w883580.v036057 p g := Set.indicator_add' _ _ _
  unfold w025060
  rw [w469651]
  simp only [Pi.add_apply, NNReal.coe_add, add_mul]
  exact integral_add (hint hf hbf) (hint hg hbg)

theorem w170699 (hW : w356041) (hA : w849085 n A) (hC : w849085 n C)
    (hAC : ∀ m, ∀ μ ∈ v383305 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {w418024 : ℝ≥0} (hBA : ∀ m μ, A m μ ≤ w418024)
    {J : Type} [Fintype J] {w175595 : J → ℕ → ℝ → ℝ≥0} {w943263 : ℝ≥0} (w517688 : ∀ j m μ, w175595 j m μ ≤ w943263)
    {ρ : J → ℕ → ℝ → ℝ≥0} (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ v383305 p, (ρ j m μ : ℝ) ≤ μ) {δ' : ℝ}
    (w472162 : 0 ≤ δ') {U : ι → Set ℝ} (hU : w584984 p δ' (w459643 p n A C ρ) U) (j : J)
    {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hc : w849085 n (w175595 j)) {ε δ : ℝ} (hε0 : 0 ≤ ε) (w316566 : ε ≤ 1)
    (w032394 : δ' * (n * (w943263 * p * (w099946 p).real Set.univ +
      ((1 + 4 * n) * (p ^ 2 + w418024 * p) + (2 * n + 3) * w418024 * p ^ 2) * (w099946 p).real Set.univ)) ≤ δ) :
    v376252 p n (a + w175595 j) C +
        ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (w175595 j m + ρ j m)) (w883580.v036057 p (A m - C m)) -
        4 * n * ε * ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (ρ j m)) (w883580.v036057 p (A m - C m)) ≤
      v376252 p n (a + w175595 j) (w514563 n U A C) +
        ∑ q ∈ Finset.range n ×ˢ Finset.univ, (w781501 n U A C q.1 q.2 : ℝ) *
          (v376252 p n (a + w175595 j) (w398937 q.1 (w868153 (U q.2))) + w025060 p (w883580.v036057 p (w175595 j q.1)) (w868153 (U q.2)) +
            ((⨅ μ : U q.2, ρ j q.1 μ : ℝ≥0) : ℝ) * w254600 p (w868153 (U q.2)) *
              (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) + δ := by
  have hb := w236393 ha hc
  rw [w165323 hW hA hC hAC hU hb]
  have w196553 : MeasurableSet (v383305 p) := by
    rw [hW.1 p]
    exact measurableSet_Ioo
  have hsplit : ∀ m ∈ Finset.range n, w025060 p (w883580.v036057 p (w175595 j m + ρ j m)) (w883580.v036057 p (A m - C m)) =
      w025060 p (w883580.v036057 p (w175595 j m)) (w883580.v036057 p (A m - C m)) + w025060 p (w883580.v036057 p (ρ j m)) (w883580.v036057 p (A m - C m)) := by
    intro m _
    refine w589730 hW (hc.1 m) (hρ j m).1 (((hA.1 m).sub (hC.1 m)).indicator w196553) (w439279 := w943263) (w269095 := p)
      (w260298 := w418024) (fun μ _ => by exact_mod_cast w517688 j m μ)
      (fun μ hμ => by
        rw [hW.1 p] at hμ
        exact ((hρ j m).2 μ (by rw [hW.1 p]; exact hμ)).trans hμ.2.le) fun μ => ?_
    by_cases hμ : μ ∈ v383305 p
    · simp only [w883580.v036057, Set.indicator_of_mem hμ]
      exact_mod_cast tsub_le_self.trans (hBA m μ)
    · simp only [w883580.v036057, Set.indicator_of_notMem hμ, NNReal.coe_zero]
      exact NNReal.coe_nonneg _
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have w328243 : ∀ m ∈ Finset.range n, w025060 p (w883580.v036057 p (w175595 j m)) (w883580.v036057 p (A m - C m)) ≤
      ∑ i, (w781501 n U A C m i : ℝ) * w025060 p (w883580.v036057 p (w175595 j m)) (w868153 (U i)) +
        δ' * (w943263 * p * (w099946 p).real Set.univ) := fun m hm =>
    w043024 hW hA hC hAC w472162 hU (Finset.mem_range.1 hm) (hc.1 m) (w517688 j m)
  have w712491 : ∀ m ∈ Finset.range n, (1 - 4 * n * ε) * w025060 p (w883580.v036057 p (ρ j m)) (w883580.v036057 p (A m - C m)) ≤
      ∑ i, (w781501 n U A C m i : ℝ) * (((⨅ μ : U i, ρ j m μ : ℝ≥0) : ℝ) * w254600 p (w868153 (U i)) *
          (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) +
        δ' * (((1 + 4 * n) * (p ^ 2 + w418024 * p) + (2 * n + 3) * w418024 * p ^ 2) * (w099946 p).real Set.univ) :=
    fun m hm => w770959 hW hA hC hAC hBA hρ w472162 hU (Finset.mem_range.1 hm) j hε0 w316566
  have s1 := Finset.sum_le_sum w328243
  have s2 := Finset.sum_le_sum w712491
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at s1 s2
  rw [← Finset.mul_sum] at s2
  have e1 : ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (w781501 n U A C q.1 q.2 : ℝ) *
        (v376252 p n (a + w175595 j) (w398937 q.1 (w868153 (U q.2))) + w025060 p (w883580.v036057 p (w175595 j q.1)) (w868153 (U q.2)) +
          ((⨅ μ : U q.2, ρ j q.1 μ : ℝ≥0) : ℝ) * w254600 p (w868153 (U q.2)) *
            (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) =
      ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
          (w781501 n U A C q.1 q.2 : ℝ) * v376252 p n (a + w175595 j) (w398937 q.1 (w868153 (U q.2))) +
        ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
          (w781501 n U A C q.1 q.2 : ℝ) * w025060 p (w883580.v036057 p (w175595 j q.1)) (w868153 (U q.2)) +
        ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (w781501 n U A C q.1 q.2 : ℝ) *
          (((⨅ μ : U q.2, ρ j q.1 μ : ℝ≥0) : ℝ) * w254600 p (w868153 (U q.2)) *
            (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) := by
    simp only [mul_add, Finset.sum_add_distrib]
  have e2 : ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
        (w781501 n U A C q.1 q.2 : ℝ) * w025060 p (w883580.v036057 p (w175595 j q.1)) (w868153 (U q.2)) =
      ∑ m ∈ Finset.range n, ∑ i, (w781501 n U A C m i : ℝ) * w025060 p (w883580.v036057 p (w175595 j m)) (w868153 (U i)) :=
    Finset.sum_product _ _ _
  have w694113 : ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (w781501 n U A C q.1 q.2 : ℝ) *
        (((⨅ μ : U q.2, ρ j q.1 μ : ℝ≥0) : ℝ) * w254600 p (w868153 (U q.2)) *
          (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) =
      ∑ m ∈ Finset.range n, ∑ i, (w781501 n U A C m i : ℝ) * (((⨅ μ : U i, ρ j m μ : ℝ≥0) : ℝ) *
          w254600 p (w868153 (U i)) * (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) :=
    Finset.sum_product _ _ _
  have w033666 : (1 - 4 * n * ε) * ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (ρ j m)) (w883580.v036057 p (A m - C m)) =
      ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (ρ j m)) (w883580.v036057 p (A m - C m)) -
        4 * n * ε * ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (ρ j m)) (w883580.v036057 p (A m - C m)) := by ring
  have w574061 : (n : ℝ) * (δ' * (w943263 * p * (w099946 p).real Set.univ)) +
      n * (δ' * (((1 + 4 * n) * (p ^ 2 + w418024 * p) + (2 * n + 3) * w418024 * p ^ 2) * (w099946 p).real Set.univ)) =
      δ' * (n * (w943263 * p * (w099946 p).real Set.univ +
        ((1 + 4 * n) * (p ^ 2 + w418024 * p) + (2 * n + 3) * w418024 * p ^ 2) * (w099946 p).real Set.univ)) := by ring
  rw [e1, e2, w694113]
  linarith

end w883580.Cone.w307353
