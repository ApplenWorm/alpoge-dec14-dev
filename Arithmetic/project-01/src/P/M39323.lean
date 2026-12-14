import Mathlib

set_option autoImplicit false

open MeasureTheory Set

namespace w675311.w776185.w260135

theorem w725020 {X F : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure X} {A T : Set X} (hT : IsOpen T) (h : A ⊆ T) {f g : X → F} (e : ∀ y ∈ T, f y = g y) :
    ∫ y in A, f y ∂μ = ∫ y in A, g y ∂μ :=
  integral_congr_ae (ae_restrict_of_ae_restrict_of_subset h ((ae_restrict_mem hT.measurableSet).mono e))

theorem w375114 {ι : Type} [Fintype ι] {a s C : ℝ} {J D : ι → ℝ} (hs : 0 ≤ s) (w847787 : ∀ l, 0 ≤ J l) (w109557 : ∀ l, 0 ≤ D l)
    (h : a ^ 2 ≤ C * ∑ l, J l) (h' : ∀ l, J l ≤ D l * s ^ 2) : a ≤ Real.sqrt (|C| * ∑ l, D l) * s := by
  have p : 0 ≤ |C| * ∑ l, D l := mul_nonneg (abs_nonneg C) (Finset.sum_nonneg fun l _ => w109557 l)
  have h1 : ∑ l, J l ≤ (∑ l, D l) * s ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun l _ => h' l
  have h2 : C * ∑ l, J l ≤ |C| * ∑ l, J l := mul_le_mul_of_nonneg_right (le_abs_self C) (Finset.sum_nonneg fun l _ => w847787 l)
  have h3 : |C| * ∑ l, J l ≤ |C| * ((∑ l, D l) * s ^ 2) := mul_le_mul_of_nonneg_left h1 (abs_nonneg C)
  refine le_trans (le_abs_self a) (abs_le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hs))
  rw [mul_pow, Real.sq_sqrt p, mul_assoc]
  exact h.trans (h2.trans h3)

theorem w497879 {X Y ι : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [CompactSpace Y] [MeasurableSpace X]
    [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] [Fintype ι] (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (Φ : X → Y) (hΦ : Continuous Φ) (U : ι → Set Y) (hU : ∀ l, IsOpen (U l)) (w511153 : ∀ y, ∃ l, y ∈ U l)
    {F : X → ℂ} {F' : Y → ℂ} (hF : Continuous F) (hF' : Continuous F')
    (h : ∀ l, ∀ A ⊆ U l, MeasurableSet A → ∫ x in Φ ⁻¹' A, F x ∂μ = ∫ y in A, F' y ∂ν) : ∫ x, F x ∂μ = ∫ y, F' y ∂ν := by
  classical
  have i : Integrable F μ := hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
  have i' : Integrable F' ν := hF'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F')
  have key : ∀ s : Finset ι, ∀ A, MeasurableSet A → (∀ y ∈ A, ∃ l ∈ s, y ∈ U l) →
      ∫ x in Φ ⁻¹' A, F x ∂μ = ∫ y in A, F' y ∂ν := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro A _ hA
      have e : A = ∅ := eq_empty_of_forall_notMem fun y hy => by
        obtain ⟨l, hl, -⟩ := hA y hy
        exact Finset.notMem_empty l hl
      simp [e]
    | insert j s _ ih =>
      intro A w636913 hA
      have m := (hU j).measurableSet
      have a := h j (A ∩ U j) inter_subset_right (w636913.inter m)
      have b := ih (A ∩ (U j)ᶜ) (w636913.inter m.compl) fun y hy => by
        obtain ⟨l, hl, hy'⟩ := hA y hy.1
        rcases Finset.mem_insert.1 hl with rfl | hl
        · exact absurd hy' hy.2
        · exact ⟨l, hl, hy'⟩
      have d : Disjoint (A ∩ U j) (A ∩ (U j)ᶜ) := disjoint_left.2 fun y p q => q.2 p.2
      rw [← inter_union_compl A (U j), preimage_union,
        setIntegral_union (d.preimage Φ) (hΦ.measurable (w636913.inter m.compl)) i.integrableOn i.integrableOn,
        setIntegral_union d (w636913.inter m.compl) i'.integrableOn i'.integrableOn, a, b]
  have k := key Finset.univ univ MeasurableSet.univ fun y _ => (w511153 y).imp fun l hl => ⟨Finset.mem_univ l, hl⟩
  rwa [preimage_univ, Measure.restrict_univ, Measure.restrict_univ] at k

end w675311.w776185.w260135
