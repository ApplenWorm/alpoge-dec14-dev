module

public import P.M65761
public import P.M09036
public import P.M77663
public import P.M56326

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w077651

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

open Classical in
def w358941 (E : w541013 L) (f : w263970 L) : w263970 L := fun τ j =>
  if j < E.w646443 ∧ E.w889942 (τ, j) = (τ, j) then E.w454603 f (τ, j) else 0

open Classical in
theorem w876103 (E : w541013 L) (f : w263970 L) (τ : L ≃ₐ[ℚ] L) (j : ℕ) :
    w358941 E f τ j = if j < E.w646443 ∧ E.w889942 (τ, j) = (τ, j) then E.w454603 f (τ, j) else 0 := rfl

theorem w469069 (E : w541013 L) {f : w263970 L} {F : ℕ} (hF : ∀ V, E.w454603 f V ≤ F) (τ : L ≃ₐ[ℚ] L) (j : ℕ) :
    w358941 E f τ j ≤ F := by
  rw [w876103]
  split_ifs
  · exact hF _
  · exact Nat.zero_le _

theorem w151377 (E : w541013 L) (f : w263970 L) (V : (L ≃ₐ[ℚ] L) × ℕ) :
    E.w454603 (w358941 E f) V = w358941 E f V.1 V.2 := by
  classical
  unfold w541013.w454603
  refine Finset.sum_eq_single V (fun b hb w713276 => ?_) (fun hV => ?_)
  · rw [Finset.mem_filter] at hb
    rw [w876103, if_neg]
    rintro ⟨_, ht⟩
    have ht' : E.w889942 b = b := ht
    exact w713276 (ht'.symm.trans hb.2)
  · rw [w876103, if_neg]
    rintro ⟨hj, ht⟩
    exact hV (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hj⟩, ht⟩)

theorem w014918 (E : w541013 L) {σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ} {f : w263970 L} (r : ℕ)
    (hσ1 : ∀ V ∈ E.v908082, ∀ k, σ V k ≤ E.A) (w732630 : ∀ V ∈ E.v908082, ∀ k, E.w454603 f V ≤ k → σ V k = 0)
    (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) : E.w740982 (E.w409180 σ r) τ k μ ≤ E.v500975 (w358941 E f) τ k μ := by
  classical
  simp only [w541013.w740982, w541013.v500975]
  refine Finset.sum_le_sum (fun j _ => ?_)
  by_cases hk : k < w358941 E f τ j
  · rw [if_pos hk]
    exact mul_le_of_le_one_left (zero_le) (w282824 E r hσ1 τ j k)
  · rw [if_neg hk]
    have h0 : E.w409180 σ r τ j k = 0 := by
      rw [w332230]
      split_ifs with hc
      · rw [w876103, if_pos ⟨hc.1, hc.2.1⟩, not_lt] at hk
        rw [w732630 _ (w637108 E hc.1 hc.2.1) k hk, zero_div, Real.toNNReal_zero]
      · rfl
    rw [h0, zero_mul]

end w077651

open w077651 in
theorem w000242 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → w263970 L) (n m F : ℕ) (Λ : ℝ), E.w745515 f n m F Λ →
      w354910.w662836 E.g m (E.w740982 (E.w409180 (E.w784329 (w755153 f)) F)) ∧
        E.w328791 m F (E.Z ^ k)⁻¹ (E.w740982 (E.w409180 (E.w784329 (w755153 f)) F)) := by
  intro k
  obtain ⟨c, hc⟩ := w219536 hH k
  refine ⟨c, fun E hE ι _ _ f n m F Λ h => ?_⟩
  have w492202 : ∀ V ∈ E.v908082, ∀ j, E.w784329 (w755153 f) V j ≤ E.A := fun V hV j =>
    (E.w097801 h hV j).trans h.w278038
  have w320812 : ∀ V ∈ E.v908082, Antitone (E.w784329 (w755153 f) V) := fun V hV =>
    (E.w528282 (w755153 f) hV).1
  have w732630 : ∀ V ∈ E.v908082, ∀ j, E.w454603 (w755153 f) V ≤ j → E.w784329 (w755153 f) V j = 0 :=
    fun V hV j hj => E.w715730 (w755153 f) hV hj
  have hon : w354910.w662836 E.g m (E.w740982 (E.w409180 (E.w784329 (w755153 f)) F)) :=
    w958108 E (w282824 E F w492202) (w221432 E F w320812)
      (fun τ j k' hk' => w153292 E _ (h.w768334.trans hk') τ j)
  refine ⟨hon, ?_⟩
  have hm1 : 1 ≤ m := h.w098468.trans h.n_le_m
  have w081952 : (1 : ℝ) ≤ E.Z := by linarith [E.w472339]
  have w896231 : (F : ℝ) ≤ E.Z ^ 3 := by
    calc (F : ℝ) ≤ m := by exact_mod_cast h.w768334
      _ ≤ E.Z := h.w032480
      _ ≤ E.Z ^ 3 := le_self_pow₀ w081952 (by norm_num)
  refine hc E hE m F _ (w358941 E (w755153 f)) hm1 h.w032480 h.w206267 w896231 (fun τ j => ?_) hon
    (fun τ k' μ => w014918 E F w492202 w732630 τ k' μ) (fun V => ?_)
  · exact (w469069 E h.w233219 τ j).trans h.w768334
  · rw [w151377]
    exact w469069 E h.w233219 V.1 V.2

end w920300.w541013

end
