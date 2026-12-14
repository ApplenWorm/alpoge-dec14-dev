module
public import P.M65761
public import P.M95856
public import P.M77663
public import P.M23469
public import P.M42796

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w614937
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w071471

theorem w458670 (g : w566519) {i t : ℕ} {μ : ℝ} (hi : μ ∈ g.w158275 i) (ht : μ ∈ g.w158275 t) : i = t := by
  have key : ∀ {a b : ℕ}, a < b → μ ∈ g.w158275 a → μ ∈ g.w158275 b → False := by
    intro a b hab ha hb
    have w812807 : a + 1 ≤ b := hab
    have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast w812807
    have h1 : g.β * Real.exp (((a : ℝ) + 1) * g.η) ≤ g.β * Real.exp ((b : ℝ) * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab' g.w890138.le)) g.w751549.le
    simp only [w566519.w158275, Set.mem_Ioc] at ha hb
    linarith [ha.2, hb.1]
  rcases lt_trichotomy i t with h | h | h
  · exact (key h hi ht).elim
  · exact h
  · exact (key h ht hi).elim

theorem w600902 (E : w541013 L) {j j' t : ℕ} (h : t ∈ E.v205952 j) (h' : t ∈ E.v205952 j') : j = j' := by
  simp only [w541013.v205952, Finset.mem_Ico] at h h'
  have key : ∀ {a b : ℕ}, a < b → t < (a + 1) * E.N₁ - 1 → b * E.N₁ ≤ t → False := by
    intro a b hab ha hb
    have h1 : (a + 1) * E.N₁ ≤ b * E.N₁ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hab)
    exact lt_irrefl t (lt_of_lt_of_le (lt_of_lt_of_le ha (Nat.sub_le _ _)) (h1.trans hb))
  rcases lt_trichotomy j j' with hl | hl | hl
  · exact (key hl h.2 h'.1).elim
  · exact hl
  · exact (key hl h'.2 h.1).elim

theorem w845413 (E : w541013 L) {j j' : ℕ} {μ : ℝ} (h : μ ∈ E.w317654 j) (h' : μ ∈ E.w317654 j') :
    j = j' := by
  simp only [w541013.w317654, Set.mem_iUnion, exists_prop] at h h'
  obtain ⟨t, ht, hμt⟩ := h
  obtain ⟨t', ht', w693231⟩ := h'
  rw [w458670 E.g hμt w693231] at ht
  exact w600902 E ht ht'

theorem w080031 (E : w541013 L) {i j : ℕ} {μ : ℝ} (hμ : μ ∈ E.g.w158275 i) :
    μ ∈ E.w317654 j ↔ i ∈ E.v205952 j := by
  simp only [w541013.w317654, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨t, ht, hμt⟩
    rwa [w458670 E.g hμ hμt]
  · intro hi
    exact ⟨i, hi, hμ⟩

theorem w638977 (E : w541013 L) {j t : ℕ} (hj : j < E.w646443) (ht : t ∈ E.v205952 j) : t < E.g.K := by
  simp only [w541013.v205952, Finset.mem_Ico] at ht
  rw [E.w749008]
  have h1 : (j + 1) * E.N₁ ≤ E.N₁ * E.w646443 := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hj)
  exact lt_of_lt_of_le ht.2 ((Nat.sub_le _ _).trans h1)

theorem w122375 (E : w541013 L) (j : ℕ) : MeasurableSet (E.w317654 j) := by
  unfold w541013.w317654
  exact Finset.measurableSet_biUnion _ (fun t _ => measurableSet_Ioc)

theorem w228148 (E : w541013 L) {v : w556548 L} (w573381 : ∀ τ j k, v τ j k ≤ 1) (τ : L ≃ₐ[ℚ] L) (k : ℕ)
    (μ : ℝ) : E.w740982 v τ k μ ≤ 1 := by
  classical
  simp only [w541013.w740982]
  by_cases hμ : ∃ j₀ ∈ Finset.range E.w646443, μ ∈ E.w317654 j₀
  · obtain ⟨j₀, w095346, w007223⟩ := hμ
    rw [Finset.sum_eq_single j₀]
    · rw [Set.indicator_of_mem w007223, Pi.one_apply, mul_one]
      exact w573381 τ j₀ k
    · intro b _ hb
      have hb' : μ ∉ E.w317654 b := fun h => hb (w845413 E h w007223)
      simp [Set.indicator_apply, hb']
    · intro h
      exact (h w095346).elim
  · rw [Finset.sum_eq_zero]
    · exact zero_le_one
    · intro j hj
      have hj' : μ ∉ E.w317654 j := fun h => hμ ⟨j, hj, h⟩
      simp [Set.indicator_apply, hj']

theorem w227588 (E : w541013 L) (v : w556548 L) (τ : L ≃ₐ[ℚ] L) : E.g.w616240 (E.w740982 v τ) := by
  classical
  refine ⟨fun k i _ μ hμ μ' hμ' => ?_, fun k μ hμ => ?_⟩
  · simp only [w541013.w740982]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 1
    by_cases hc : i ∈ E.v205952 j
    · rw [Set.indicator_of_mem ((w080031 E hμ).2 hc),
        Set.indicator_of_mem ((w080031 E hμ').2 hc)]
      rfl
    · have h1 : μ ∉ E.w317654 j := fun h => hc ((w080031 E hμ).1 h)
      have h2 : μ' ∉ E.w317654 j := fun h => hc ((w080031 E hμ').1 h)
      simp [Set.indicator_apply, h1, h2]
  · simp only [w541013.w740982]
    refine Finset.sum_eq_zero (fun j hj => ?_)
    have h1 : μ ∉ E.w317654 j := by
      intro h
      simp only [w541013.w317654, Set.mem_iUnion, exists_prop] at h
      obtain ⟨t, ht, hμt⟩ := h
      exact hμ t (w638977 E (Finset.mem_range.mp hj) ht) hμt
    simp [Set.indicator_apply, h1]

theorem w958108 (E : w541013 L) {v : w556548 L} {m : ℕ} (w573381 : ∀ τ j k, v τ j k ≤ 1)
    (hanti : ∀ τ j k, v τ j (k + 1) ≤ v τ j k) (hm : ∀ τ j k, m ≤ k → v τ j k = 0) : w354910.w662836 E.g m (E.w740982 v) := by
  intro τ
  refine ⟨⟨fun k => ?_, ⟨1, fun k μ => w228148 E w573381 τ k μ⟩, fun k μ => ?_, fun k hk => ?_⟩,
    w227588 E v τ, fun k μ => w228148 E w573381 τ k μ⟩
  · show Measurable (fun μ => ∑ j ∈ Finset.range E.w646443, v τ j k * (E.w317654 j).indicator 1 μ)
    exact Finset.measurable_sum _
      (fun j _ => (measurable_one.indicator (w122375 E j)).const_mul _)
  · simp only [w541013.w740982]
    exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hanti τ j k) (zero_le))
  · funext μ
    have h0 : ∀ j, v τ j k = 0 := fun j => hm τ j k hk
    simp only [w541013.w740982, h0, zero_mul, Finset.sum_const_zero, Pi.zero_apply]

theorem w962296 (E : w541013 L) {v : w556548 L} {g : w263970 L} (w573381 : ∀ τ j k, v τ j k ≤ 1)
    (h0 : ∀ τ j k, ¬ k < g τ j → v τ j k = 0) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    E.w740982 v τ k μ ≤ E.v500975 g τ k μ := by
  classical
  simp only [w541013.w740982, w541013.v500975]
  refine Finset.sum_le_sum (fun j _ => ?_)
  by_cases hk : k < g τ j
  · rw [if_pos hk]
    exact mul_le_of_le_one_left (zero_le) (w573381 τ j k)
  · rw [if_neg hk, h0 τ j k hk, zero_mul]

theorem w954945 (E : w541013 L) (x : (L ≃ₐ[ℚ] L) × ℕ) : E.w889942 (E.w889942 x) = E.w889942 x := by
  have hm := E.w132638
  have h1 := Nat.div_add_mod' (E.w646443 - 1 - x.2) E.m₁
  have h2 := Nat.mod_lt (E.w646443 - 1 - x.2) (show E.m₁ > 0 by omega)
  have h3 := Nat.div_mul_le_self (E.w646443 - 1 - x.2) E.m₁
  have h0 : (E.w646443 - 1 - (x.2 + (E.w646443 - 1 - x.2) / E.m₁ * E.m₁)) / E.m₁ = 0 := by
    apply Nat.div_eq_of_lt
    omega
  show (E.w196953⁻¹ ^ ((E.w646443 - 1 - (x.2 + (E.w646443 - 1 - x.2) / E.m₁ * E.m₁)) / E.m₁) *
      (E.w196953⁻¹ ^ ((E.w646443 - 1 - x.2) / E.m₁) * x.1),
    x.2 + (E.w646443 - 1 - x.2) / E.m₁ * E.m₁ + (E.w646443 - 1 - (x.2 + (E.w646443 - 1 - x.2) / E.m₁ * E.m₁)) / E.m₁ * E.m₁) =
      (E.w196953⁻¹ ^ ((E.w646443 - 1 - x.2) / E.m₁) * x.1, x.2 + (E.w646443 - 1 - x.2) / E.m₁ * E.m₁)
  rw [h0, pow_zero, one_mul, zero_mul, add_zero]

theorem w182221 (E : w541013 L) {x : (L ≃ₐ[ℚ] L) × ℕ} (hx : x.2 < E.w646443) : (E.w889942 x).2 < E.w646443 := by
  have h3 := Nat.div_mul_le_self (E.w646443 - 1 - x.2) E.m₁
  show x.2 + (E.w646443 - 1 - x.2) / E.m₁ * E.m₁ < E.w646443
  omega

end w071471

end w920300.w541013.w614937
