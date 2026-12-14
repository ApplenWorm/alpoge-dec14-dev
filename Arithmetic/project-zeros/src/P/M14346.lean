module
public import P.M91504

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w094313
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem w661532 (g : w566519) {i j : ℕ} (hij : i < j) : Disjoint (g.w158275 i) (g.w158275 j) := by
  rw [Set.disjoint_left]
  rintro μ ⟨-, h1⟩ ⟨h2, -⟩
  have hc : ((i : ℝ) + 1) ≤ j := by exact_mod_cast Nat.succ_le_of_lt hij
  have e : Real.exp (((i : ℝ) + 1) * g.η) ≤ Real.exp ((j : ℝ) * g.η) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc g.w890138.le)
  have := mul_le_mul_of_nonneg_left e g.w751549.le
  linarith

private theorem w936080 (g : w566519) {i j : ℕ} (hij : i ≠ j) : Disjoint (g.w158275 i) (g.w158275 j) := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact w661532 g h
  · exact (w661532 g h).symm

private theorem w080031 (E : w541013 L) {i j : ℕ} {μ : ℝ} (hμ : μ ∈ E.g.w158275 i) :
    μ ∈ E.w317654 j ↔ i ∈ E.v205952 j := by
  simp only [w541013.w317654, Set.mem_iUnion₂]
  constructor
  · rintro ⟨t, ht, hμt⟩
    by_cases hti : t = i
    · exact hti ▸ ht
    · exact absurd hμ (Set.disjoint_left.mp (w936080 E.g hti) hμt)
  · intro hi
    exact ⟨i, hi, hμ⟩

private theorem w676114 (E : w541013 L) {t j j' : ℕ} (h : t ∈ E.v205952 j) (h' : t ∈ E.v205952 j') :
    j = j' := by
  simp only [w541013.v205952, Finset.mem_Ico] at h h'
  have hN : 0 < E.N₁ := lt_of_lt_of_le two_pos E.w477225
  have a1 : j < j' + 1 := Nat.lt_of_mul_lt_mul_right (a := E.N₁) (by omega)
  have a2 : j' < j + 1 := Nat.lt_of_mul_lt_mul_right (a := E.N₁) (by omega)
  omega

private theorem w152019 (E : w541013 L) {j j' : ℕ} {μ : ℝ} (h : μ ∈ E.w317654 j)
    (h' : μ ∈ E.w317654 j') : j = j' := by
  have h0 := h
  simp only [w541013.w317654, Set.mem_iUnion₂] at h0
  obtain ⟨t, ht, hμt⟩ := h0
  exact w676114 E ht ((w080031 E hμt).mp h')

private theorem w122375 (E : w541013 L) (j : ℕ) : MeasurableSet (E.w317654 j) := by
  simp only [w541013.w317654]
  exact Finset.measurableSet_biUnion _ fun t _ => by
    simp only [w566519.w158275]
    exact measurableSet_Ioc

theorem w918175 (E : w541013 L) {m r : ℕ} {f : w541013.w263970 L} (h : E.v887503 m r f) : w354910.w662836 E.g m (E.v500975 f) := by
  obtain ⟨F, ⟨-, -, hle⟩, w617340⟩ := h
  have hfm : ∀ τ j, f τ j ≤ m := fun τ j => w617340 ▸ hle r le_rfl τ j
  intro τ
  have w399561 : ∀ k μ, E.v500975 f τ k μ ≤ 1 := by
    intro k μ
    simp only [w541013.v500975]
    by_cases hex : ∃ j ∈ Finset.range E.w646443, μ ∈ E.w317654 j
    · obtain ⟨j, hj, hμ⟩ := hex
      rw [Finset.sum_eq_single j]
      · split_ifs
        · simp [Set.indicator_of_mem hμ]
        · exact zero_le_one
      · intro j' _ w713276
        have hμ' : μ ∉ E.w317654 j' := fun h' => w713276 (w152019 E h' hμ)
        simp [Set.indicator_of_notMem hμ']
      · intro hj'
        exact absurd hj hj'
    · push_neg at hex
      refine (Finset.sum_eq_zero fun j hj => ?_).le.trans zero_le_one
      simp [Set.indicator_of_notMem (hex j hj)]
  refine ⟨⟨fun k => ?_, ⟨1, w399561⟩, fun k μ => ?_, fun k hk => ?_⟩, ⟨fun k i hi μ hμ μ' hμ' => ?_, fun k μ hμ => ?_⟩,
    w399561⟩
  · show Measurable fun μ => ∑ j ∈ Finset.range E.w646443,
      (if k < f τ j then (E.w317654 j).indicator 1 μ else 0)
    refine Finset.measurable_sum _ fun j _ => ?_
    split_ifs
    · exact measurable_const.indicator (w122375 E j)
    · exact measurable_const
  · simp only [w541013.v500975]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (by omega) h2
    · positivity
    · exact le_rfl
  · funext μ
    simp only [w541013.v500975, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : ¬ k < f τ j := by have := hfm τ j; omega
    simp [this]
  · simp only [w541013.v500975]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : μ ∈ E.w317654 j ↔ μ' ∈ E.w317654 j :=
      (w080031 E hμ).trans (w080031 E hμ').symm
    by_cases hj : μ ∈ E.w317654 j
    · simp [Set.indicator_of_mem hj, Set.indicator_of_mem (e.mp hj)]
    · simp [Set.indicator_of_notMem hj, Set.indicator_of_notMem (fun h' => hj (e.mpr h'))]
  · simp only [w541013.v500975]
    refine Finset.sum_eq_zero fun j hj => ?_
    have w257032 : μ ∉ E.w317654 j := by
      intro w660186
      simp only [w541013.w317654, Set.mem_iUnion₂] at w660186
      obtain ⟨t, ht, hμt⟩ := w660186
      have w706711 : j < E.w646443 := Finset.mem_range.mp hj
      have w858620 : t < E.g.K := by
        simp only [w541013.v205952, Finset.mem_Ico] at ht
        have h3 : (j + 1) * E.N₁ ≤ E.w646443 * E.N₁ := Nat.mul_le_mul_right _ w706711
        have h4 := E.w749008
        rw [h4, Nat.mul_comm E.N₁]
        omega
      exact hμ t w858620 hμt
    simp [Set.indicator_of_notMem w257032]

end w920300.w094313

end
