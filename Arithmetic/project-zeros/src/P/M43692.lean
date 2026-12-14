module

public import P.M95856
public import P.M09036
public import P.M09873

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w777362
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w528179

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

theorem w638977 (E : w541013 L) {j t : ℕ} (hj : j < E.w646443) (ht : t ∈ E.v205952 j) : t < E.g.K := by
  simp only [w541013.v205952, Finset.mem_Ico] at ht
  rw [E.w749008]
  have h1 : (j + 1) * E.N₁ ≤ E.N₁ * E.w646443 := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hj)
  exact lt_of_lt_of_le ht.2 ((Nat.sub_le _ _).trans h1)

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

theorem w080031 (E : w541013 L) {i j : ℕ} {μ : ℝ} (hμ : μ ∈ E.g.w158275 i) :
    μ ∈ E.w317654 j ↔ i ∈ E.v205952 j := by
  simp only [w541013.w317654, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨t, ht, hμt⟩
    rwa [w458670 E.g hμ hμt]
  · intro hi
    exact ⟨i, hi, hμ⟩

theorem w845413 (E : w541013 L) {j j' : ℕ} {μ : ℝ} (h : μ ∈ E.w317654 j) (h' : μ ∈ E.w317654 j') : j = j' := by
  simp only [w541013.w317654, Set.mem_iUnion, exists_prop] at h h'
  obtain ⟨t, ht, hμt⟩ := h
  obtain ⟨t', ht', w693231⟩ := h'
  rw [w458670 E.g hμt w693231] at ht
  exact w600902 E ht ht'

theorem w122375 (E : w541013 L) (j : ℕ) : MeasurableSet (E.w317654 j) := by
  unfold w541013.w317654
  exact Finset.measurableSet_biUnion _ (fun t _ => measurableSet_Ioc)

open Classical in
theorem w332230 (E : w541013 L) (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ) (r : ℕ) (τ : L ≃ₐ[ℚ] L) (j k : ℕ) :
    E.w409180 σ r τ j k =
      if j < E.w646443 ∧ E.w889942 (τ, j) = (τ, j) ∧ k < r then (σ (τ, j) k / (E.A : ℝ)).toNNReal else 0 := rfl

theorem w637108 (E : w541013 L) {τ : L ≃ₐ[ℚ] L} {j : ℕ} (hj : j < E.w646443) (ht : E.w889942 (τ, j) = (τ, j)) :
    (τ, j) ∈ E.v908082 := by
  classical
  simp only [w541013.v908082, Finset.mem_image]
  exact ⟨(τ, j), by simp [hj], ht⟩

theorem w282824 (E : w541013 L) {σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ} (r : ℕ)
    (hσ : ∀ V ∈ E.v908082, ∀ k, σ V k ≤ E.A) (τ : L ≃ₐ[ℚ] L) (j k : ℕ) : E.w409180 σ r τ j k ≤ 1 := by
  rw [w332230]
  split_ifs with hc
  · have h1 : σ (τ, j) k / (E.A : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (hσ _ (w637108 E hc.1 hc.2.1) k) E.A.coe_nonneg
    exact (Real.toNNReal_le_toNNReal h1).trans_eq Real.toNNReal_one
  · exact zero_le_one

theorem w221432 (E : w541013 L) {σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ} (r : ℕ)
    (hσ : ∀ V ∈ E.v908082, Antitone (σ V)) (τ : L ≃ₐ[ℚ] L) (j k : ℕ) :
    E.w409180 σ r τ j (k + 1) ≤ E.w409180 σ r τ j k := by
  rw [w332230, w332230]
  by_cases hc : j < E.w646443 ∧ E.w889942 (τ, j) = (τ, j) ∧ k + 1 < r
  · have w370123 : k < r := by have := hc.2.2; omega
    have hc' : j < E.w646443 ∧ E.w889942 (τ, j) = (τ, j) ∧ k < r := ⟨hc.1, hc.2.1, w370123⟩
    rw [if_pos hc, if_pos hc']
    exact Real.toNNReal_le_toNNReal
      (div_le_div_of_nonneg_right (hσ _ (w637108 E hc.1 hc.2.1) (Nat.le_succ k)) E.A.coe_nonneg)
  · rw [if_neg hc]
    exact zero_le

theorem w153292 (E : w541013 L) (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ) {r k : ℕ} (hk : r ≤ k)
    (τ : L ≃ₐ[ℚ] L) (j : ℕ) : E.w409180 σ r τ j k = 0 := by
  rw [w332230, if_neg]
  rintro ⟨_, _, h⟩
  omega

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

theorem w254895 (E : w541013 L) {v : w556548 L} {m : ℕ} (w573381 : ∀ τ j k, v τ j k ≤ 1)
    (hanti : ∀ τ j k, v τ j (k + 1) ≤ v τ j k) (hm : ∀ τ j k, m ≤ k → v τ j k = 0) (τ : L ≃ₐ[ℚ] L) :
    w849085 m (E.w740982 v τ) := by
  refine ⟨fun k => ?_, ⟨1, fun k μ => w228148 E w573381 τ k μ⟩, fun k μ => ?_, fun k hk => ?_⟩
  · show Measurable (fun μ => ∑ j ∈ Finset.range E.w646443, v τ j k * (E.w317654 j).indicator 1 μ)
    exact Finset.measurable_sum _
      (fun j _ => (measurable_one.indicator (w122375 E j)).const_mul _)
  · simp only [w541013.w740982]
    exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hanti τ j k) (zero_le))
  · funext μ
    have h0 : ∀ j, v τ j k = 0 := fun j => hm τ j k hk
    simp only [w541013.w740982, h0, zero_mul, Finset.sum_const_zero, Pi.zero_apply]

theorem w958108 (E : w541013 L) {v : w556548 L} {m : ℕ} (w573381 : ∀ τ j k, v τ j k ≤ 1)
    (hanti : ∀ τ j k, v τ j (k + 1) ≤ v τ j k) (hm : ∀ τ j k, m ≤ k → v τ j k = 0) : w354910.w662836 E.g m (E.w740982 v) :=
  fun τ => ⟨w254895 E w573381 hanti hm τ, w227588 E v τ, fun k μ => w228148 E w573381 τ k μ⟩

theorem w080536 (E : w541013 L) (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ) {m F : ℕ} (hF : F ≤ m)
    (h0 : ∀ V j, 0 ≤ σ V j) (h1 : ∀ V j, σ V j ≤ E.A) :
    (E.A : ℝ) ^ 2 * w979548 m (E.w740982 (E.w409180 σ F)) (E.w740982 (E.w409180 σ F)) =
      ∑ V ∈ E.v908082, E.w348346 * ∑ j ∈ Finset.range F, σ V j ^ 2 := by
  classical
  have hind : ∀ j μ, (E.w317654 j).indicator (1 : ℝ → ℝ) μ =
      ∑ t ∈ E.v205952 j, (E.g.w158275 t).indicator (1 : ℝ → ℝ) μ := by
    intro j μ
    by_cases h : μ ∈ E.w317654 j
    · obtain ⟨t, ht, hμt⟩ : ∃ t ∈ E.v205952 j, μ ∈ E.g.w158275 t := by
        simpa [w541013.w317654] using h
      rw [Set.indicator_of_mem h, Finset.sum_eq_single t (fun t' _ ht' => Set.indicator_of_notMem
        (fun h => ht' (w458670 E.g h hμt)) _) (fun h' => absurd ht h'),
        Set.indicator_of_mem hμt]
    · rw [Set.indicator_of_notMem h]
      refine (Finset.sum_eq_zero fun t ht => Set.indicator_of_notMem (fun hμ => h ?_) _).symm
      simp only [w541013.w317654, Set.mem_iUnion]
      exact ⟨t, ht, hμ⟩
  have hcard : ∀ j, ((E.v205952 j).card : ℝ) = (E.N₁ : ℝ) - 1 := by
    intro j
    have h2 := E.w477225
    have e : (j + 1) * E.N₁ - 1 - j * E.N₁ = E.N₁ - 1 := by rw [Nat.add_mul, one_mul]; omega
    rw [w541013.v205952, Nat.card_Ico, e, Nat.cast_sub (by omega), Nat.cast_one]
  have w458778 : ∀ j, IntegrableOn (fun μ : ℝ => (E.w317654 j).indicator (1 : ℝ → ℝ) μ / μ) (Set.Ioi 0) := by
    intro j
    simp_rw [hind, Finset.sum_div]
    exact integrable_finset_sum _ fun t _ => w015655.w504552 E.g t
  have w347990 : ∀ j, ∫ μ in Set.Ioi (0 : ℝ), (E.w317654 j).indicator (1 : ℝ → ℝ) μ / μ = E.w348346 := by
    intro j
    simp_rw [hind, Finset.sum_div]
    rw [integral_finsetSum _ fun t _ => w015655.w504552 E.g t]
    simp_rw [w015655.w874096]
    rw [Finset.sum_const, nsmul_eq_mul, hcard, w541013.w348346]
  have hsq : ∀ τ k μ, ((E.w740982 (E.w409180 σ F) τ k μ : ℝ≥0) : ℝ) * ((E.w740982 (E.w409180 σ F) τ k μ : ℝ≥0) : ℝ) =
      ∑ j ∈ Finset.range E.w646443, (E.w409180 σ F τ j k : ℝ) ^ 2 * (E.w317654 j).indicator (1 : ℝ → ℝ) μ := by
    intro τ k μ
    simp only [w541013.w740982, NNReal.coe_sum]
    by_cases hμ : ∃ j₀ ∈ Finset.range E.w646443, μ ∈ E.w317654 j₀
    · obtain ⟨j₀, w095346, w007223⟩ := hμ
      have hz : ∀ b ∈ Finset.range E.w646443, b ≠ j₀ → μ ∉ E.w317654 b :=
        fun b _ hb h => hb (w845413 E h w007223)
      have e1 : ∑ j ∈ Finset.range E.w646443, ((E.w409180 σ F τ j k * (E.w317654 j).indicator 1 μ : ℝ≥0) : ℝ) =
          E.w409180 σ F τ j₀ k := by
        rw [Finset.sum_eq_single j₀]
        · simp [Set.indicator_apply, w007223]
        · intro b hb hbj
          simp [Set.indicator_apply, hz b hb hbj]
        · intro h
          exact (h w095346).elim
      have e2 : ∑ j ∈ Finset.range E.w646443, (E.w409180 σ F τ j k : ℝ) ^ 2 * (E.w317654 j).indicator (1 : ℝ → ℝ) μ =
          (E.w409180 σ F τ j₀ k : ℝ) ^ 2 := by
        rw [Finset.sum_eq_single j₀]
        · simp [Set.indicator_apply, w007223]
        · intro b hb hbj
          simp [Set.indicator_apply, hz b hb hbj]
        · intro h
          exact (h w095346).elim
      rw [e1, e2, sq]
    · have hz : ∀ j ∈ Finset.range E.w646443, μ ∉ E.w317654 j := fun j hj h => hμ ⟨j, hj, h⟩
      have e1 : ∑ j ∈ Finset.range E.w646443, ((E.w409180 σ F τ j k * (E.w317654 j).indicator 1 μ : ℝ≥0) : ℝ) = 0 :=
        Finset.sum_eq_zero fun j hj => by simp [Set.indicator_apply, hz j hj]
      have e2 : ∑ j ∈ Finset.range E.w646443, (E.w409180 σ F τ j k : ℝ) ^ 2 * (E.w317654 j).indicator (1 : ℝ → ℝ) μ =
          0 := Finset.sum_eq_zero fun j hj => by simp [Set.indicator_apply, hz j hj]
      rw [e1, e2, mul_zero]
  have w054073 : ∀ τ k, ∫ μ in Set.Ioi (0 : ℝ),
      ((E.w740982 (E.w409180 σ F) τ k μ : ℝ≥0) : ℝ) * ((E.w740982 (E.w409180 σ F) τ k μ : ℝ≥0) : ℝ) / μ =
        ∑ j ∈ Finset.range E.w646443, (E.w409180 σ F τ j k : ℝ) ^ 2 * E.w348346 := by
    intro τ k
    have h : (fun μ : ℝ => ((E.w740982 (E.w409180 σ F) τ k μ : ℝ≥0) : ℝ) *
        ((E.w740982 (E.w409180 σ F) τ k μ : ℝ≥0) : ℝ) / μ) = fun μ =>
        ∑ j ∈ Finset.range E.w646443, (E.w409180 σ F τ j k : ℝ) ^ 2 * ((E.w317654 j).indicator (1 : ℝ → ℝ) μ / μ) := by
      funext μ
      rw [hsq, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => mul_div_assoc _ _ _
    rw [h, integral_finsetSum _ fun j _ => (w458778 j).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, w347990]
  have hθ : ∀ τ j k, (E.A : ℝ) ^ 2 * (E.w409180 σ F τ j k : ℝ) ^ 2 =
      if j < E.w646443 ∧ E.w889942 (τ, j) = (τ, j) ∧ k < F then σ (τ, j) k ^ 2 else 0 := by
    intro τ j k
    rw [← mul_pow]
    unfold w541013.w409180
    split_ifs with h
    · rw [Real.coe_toNNReal _ (div_nonneg (h0 _ _) E.A.coe_nonneg)]
      rcases eq_or_ne (E.A : ℝ) 0 with hA | hA
      · have w860464 := h1 (τ, j) k
        rw [hA] at w860464 ⊢
        have : σ (τ, j) k = 0 := le_antisymm w860464 (h0 _ _)
        rw [this]
        ring
      · field_simp
    · simp
  have hfix : ∀ x : (L ≃ₐ[ℚ] L) × ℕ, x.2 < E.w646443 →
      E.w889942 (E.w889942 x) = E.w889942 x ∧ (E.w889942 x).2 < E.w646443 := by
    rintro ⟨τ', j'⟩ hj'
    have hm := E.w132638
    have h1 := Nat.mod_add_div (E.w646443 - 1 - j') E.m₁
    have h2 := Nat.mod_lt (E.w646443 - 1 - j') (by omega : 0 < E.m₁)
    rw [mul_comm] at h1
    have w532320 : (E.w646443 - 1 - (j' + (E.w646443 - 1 - j') / E.m₁ * E.m₁)) / E.m₁ = 0 :=
      Nat.div_eq_of_lt (by simp only at hj'; omega)
    refine ⟨?_, ?_⟩
    · show (E.w196953⁻¹ ^ ((E.w646443 - 1 - (j' + (E.w646443 - 1 - j') / E.m₁ * E.m₁)) / E.m₁) *
          (E.w196953⁻¹ ^ ((E.w646443 - 1 - j') / E.m₁) * τ'),
          j' + (E.w646443 - 1 - j') / E.m₁ * E.m₁ + (E.w646443 - 1 - (j' + (E.w646443 - 1 - j') / E.m₁ * E.m₁)) / E.m₁ * E.m₁) =
        (E.w196953⁻¹ ^ ((E.w646443 - 1 - j') / E.m₁) * τ', j' + (E.w646443 - 1 - j') / E.m₁ * E.m₁)
      rw [w532320, pow_zero, one_mul, zero_mul, add_zero]
    · show j' + (E.w646443 - 1 - j') / E.m₁ * E.m₁ < E.w646443
      simp only at hj'
      omega
  have w927450 : E.v908082 = (Finset.univ ×ˢ Finset.range E.w646443).filter (fun x => E.w889942 x = x) := by
    ext x
    simp only [w541013.v908082, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and, Finset.mem_range]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(hfix y hy).2, (hfix y hy).1⟩
    · rintro ⟨hx, hx'⟩
      exact ⟨x, hx, hx'⟩
  unfold w979548 w081091
  simp_rw [w054073]
  rw [w927450, Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp_rw [Finset.mul_sum, ← mul_assoc, hθ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < E.w646443 := Finset.mem_range.1 hj
  by_cases ht : E.w889942 (τ, j) = (τ, j)
  · simp only [hj', ht, true_and, if_true, ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    have e : (Finset.range m).filter (· < F) = Finset.range F := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [e]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · simp [ht]

end w528179

end w920300.w541013.w777362

end
