module

public import P.M24752
public import P.M38826
public import P.M52190

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace w883580
open w357961 MeasureTheory

def w726018 (g : w566519) (S : v088177 g) (hi s : ℝ) (P : ℕ) (i : ℕ) : ℝ :=
  if S.φ i ≠ 0 ∧ S.f i ≠ 0 ∧ 3 * hi / P ≤ g.β * Real.exp (i * g.η) then
    min (g.β * Real.exp (i * g.η)) (s / S.f i)
  else 0

def w775606 (g : w566519) (S : v088177 g) (hi s : ℝ) (P : ℕ) (w056814 : ℝ) (k : ℕ) : ℕ → ℝ → ℝ≥0 :=
  fun m μ => ∑ i ∈ Finset.range g.K,
    ((((S.f i - (m + k) : ℕ) : ℝ) * w726018 g S hi s P i / w056814).toNNReal) * (g.w158275 i).indicator 1 μ

private theorem w458670 {g : w566519} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.w158275 i) (hj : μ ∈ g.w158275 j) :
    i = j := by
  have key : ∀ a b : ℕ, μ ∈ g.w158275 a → μ ∈ g.w158275 b → a < b → False := by
    intro a b ha hb hab
    have h1 : ((a : ℝ) + 1) * g.η ≤ (b : ℝ) * g.η := by
      have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
      exact mul_le_mul_of_nonneg_right this g.w890138.le
    have h2 : g.β * Real.exp (((a : ℝ) + 1) * g.η) ≤ g.β * Real.exp ((b : ℝ) * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) g.w751549.le
    simp only [w566519.w158275, Set.mem_Ioc] at ha hb
    linarith [ha.2, hb.1]
  rcases lt_trichotomy i j with h | h | h
  · exact (key i j hi hj h).elim
  · exact h
  · exact (key j i hj hi h).elim

private theorem w490307 {R : Type*} [Semiring R] {g : w566519} (c : ℕ → R) {j : ℕ} (hj : j < g.K)
    {μ : ℝ} (hμ : μ ∈ g.w158275 j) :
    ∑ i ∈ Finset.range g.K, c i * (g.w158275 i).indicator 1 μ = c j := by
  rw [Finset.sum_eq_single j]
  · simp [hμ]
  · intro i _ hij
    have : μ ∉ g.w158275 i := fun h => hij (w458670 h hμ)
    simp [this]
  · intro h
    exact absurd (Finset.mem_range.mpr hj) h

private theorem w729523 {R : Type*} [Semiring R] {g : w566519} (c : ℕ → R) {μ : ℝ}
    (h : ∀ i < g.K, μ ∉ g.w158275 i) :
    ∑ i ∈ Finset.range g.K, c i * (g.w158275 i).indicator 1 μ = 0 :=
  Finset.sum_eq_zero fun i hi => by simp [h i (Finset.mem_range.mp hi)]

private theorem w705114 (g : w566519) (S : v088177 g) (hi : ℝ) {s : ℝ} (hs : 0 ≤ s) (P i : ℕ) :
    0 ≤ w726018 g S hi s P i := by
  unfold w726018
  split_ifs
  · exact le_min (mul_pos g.w751549 (Real.exp_pos _)).le (div_nonneg hs (Nat.cast_nonneg _))
  · exact le_rfl

private theorem w502741 (g : w566519) (S : v088177 g) (hi : ℝ) {s : ℝ} (hs : 0 ≤ s) (P i : ℕ) :
    (S.f i : ℝ) * w726018 g S hi s P i ≤ s := by
  unfold w726018
  split_ifs with h
  · have hf : (0 : ℝ) < S.f i := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h.2.1)
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hf.le).trans (le_of_eq (by field_simp))
  · simpa using hs

theorem w389565 (n : ℕ) (g : w566519) (P : Nat.Primes) (S : v088177 g) (hi : ℝ) (hf : ∀ i, S.f i ≤ n)
    {s w056814 : ℝ} (hs : 0 ≤ s) (w106705 : s ≤ w056814) (k : ℕ) :
    w849085 n (w775606 g S hi s P w056814 k) ∧ g.w616240 (w775606 g S hi s P w056814 k) ∧
      ∀ m μ, w775606 g S hi s P w056814 k m μ ≤ 1 := by
  have w847779 : 0 ≤ w056814 := hs.trans w106705
  have hle : ∀ m μ, w775606 g S hi s P w056814 k m μ ≤ 1 := by
    intro m μ
    have w639332 : ∀ i, ((((S.f i - (m + k) : ℕ) : ℝ) * w726018 g S hi s P i / w056814).toNNReal) ≤ 1 := by
      intro i
      rw [Real.toNNReal_le_one]
      refine div_le_one_of_le₀ ?_ w847779
      have h1 : ((S.f i - (m + k) : ℕ) : ℝ) ≤ S.f i := by exact_mod_cast Nat.sub_le _ _
      calc ((S.f i - (m + k) : ℕ) : ℝ) * w726018 g S hi s P i
          ≤ S.f i * w726018 g S hi s P i :=
            mul_le_mul_of_nonneg_right h1 (w705114 g S hi hs P i)
        _ ≤ s := w502741 g S hi hs P i
        _ ≤ w056814 := w106705
    unfold w775606
    by_cases h : ∃ j < g.K, μ ∈ g.w158275 j
    · obtain ⟨j, hj, hμ⟩ := h
      rw [w490307 (fun i => ((((S.f i - (m + k) : ℕ) : ℝ) * w726018 g S hi s P i / w056814).toNNReal))
        hj hμ]
      exact w639332 j
    · push Not at h
      rw [w729523 _ h]
      exact zero_le_one
  refine ⟨⟨fun m => ?_, ⟨1, hle⟩, fun m μ => ?_, fun m hm => ?_⟩, ⟨fun m i w838541 μ hμ μ' hμ' => ?_, fun m μ h => ?_⟩, hle⟩
  · unfold w775606
    exact Finset.measurable_sum _ fun i _ =>
      measurable_const.mul (measurable_const.indicator (by simp only [w566519.w158275]; exact measurableSet_Ioc))
  · unfold w775606
    refine Finset.sum_le_sum fun i _ => ?_
    refine mul_le_mul_of_nonneg_right (Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right ?_ w847779))
      (by positivity)
    refine mul_le_mul_of_nonneg_right ?_ (w705114 g S hi hs P i)
    exact_mod_cast Nat.sub_le_sub_left (by omega) _
  · funext μ
    unfold w775606
    refine Finset.sum_eq_zero fun i _ => ?_
    have := hf i
    rw [Nat.sub_eq_zero_of_le (by omega : S.f i ≤ m + k)]
    simp
  · unfold w775606
    rw [w490307 (fun i => ((((S.f i - (m + k) : ℕ) : ℝ) * w726018 g S hi s P i / w056814).toNNReal))
        w838541 hμ,
      w490307 (fun i => ((((S.f i - (m + k) : ℕ) : ℝ) * w726018 g S hi s P i / w056814).toNNReal))
        w838541 hμ']
  · unfold w775606
    exact w729523 _ h

theorem w794048 (g : w566519) (S : v088177 g) (hi : ℝ) (P : ℕ) {s w056814 : ℝ} (hs : 0 ≤ s)
    (w106705 : 0 < w056814) (k m : ℕ) (μ : ℝ) :
    (s / w056814).toNNReal * w775606 g S hi s P s k m μ = w775606 g S hi s P w056814 k m μ := by
  unfold w775606
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc]
  congr 1
  rcases hs.eq_or_lt with rfl | hs'
  · have h0 : w726018 g S hi 0 P i = 0 := by
      unfold w726018
      split_ifs
      · simp [min_eq_right (mul_pos g.w751549 (Real.exp_pos _)).le]
      · rfl
    simp [h0]
  · rw [← Real.toNNReal_mul (div_nonneg hs w106705.le)]
    congr 1
    field_simp

end w883580
