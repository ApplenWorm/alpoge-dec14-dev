module
public import P.M89454

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone.w885806
open w357961 w357961.w080701 w357961.w560388

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] {N : Finset (OnePoint (ZMod p))} {n : ℕ}
  {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {U : ι → Set ℝ} {ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0}

theorem w144408 {γ : ℕ → ι → ℝ≥0} (hγ : ∀ m, n ≤ m → γ m = 0) (t : ℝ≥0) (i : ℕ) (μ : ℝ)
    (f : Set ℝ → ℕ → ℝ≥0 → ℕ → ℝ → ℝ≥0)
    (hf : ∀ V m j, f V m t j = if j < m then w868153 V else if j = m then t • w868153 V else 0) :
    ∑ q ∈ Finset.range n ×ˢ Finset.univ, γ q.1 q.2 * f (U q.2) q.1 t i μ =
      ∑ m ∈ (Finset.range n).filter (i < ·), w626881 U γ m μ + t * w626881 U γ i μ := by
  classical
  rw [Finset.sum_product]
  have inner : ∀ m, ∑ i' : ι, γ m i' * f (U i') m t i μ =
      (if i < m then w626881 U γ m μ else 0) + (if i = m then t * w626881 U γ m μ else 0) := by
    intro m
    simp only [hf]
    by_cases h1 : i < m
    · have h2 : i ≠ m := by omega
      simp [h1, h2, w626881]
    · by_cases h2 : i = m
      · subst h2
        simp [w626881, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_left_comm]
      · simp [h1, h2]
  rw [Finset.sum_congr rfl fun m _ => inner m, Finset.sum_add_distrib, ← Finset.sum_filter]
  congr 1
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · have : n ≤ i := by simpa using h
    simp [w626881, hγ i this]

theorem w052723 (H : w875249 N n a c U ω) (i : ℕ) :
    w883580.v036057 p (w418272 N a c i) = ∑ q ∈ Finset.range n ×ˢ Finset.univ,
      (w422785 N n ω) q.1 q.2 • w883580.v036057 p (w287704 (U q.2) q.1 (N.card : ℝ≥0)⁻¹ i) + w883580.v036057 p ((w705425 N n a c U (w422785 N n ω)) i) := by
  have hγ : ∀ m, n ≤ m → (w422785 N n ω) m = 0 := fun m hm => by
    funext i'
    simp [w422785, not_lt.2 hm]
  funext μ
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hμ : μ ∈ v383305 p
  · simp only [w883580.v036057, Set.indicator_of_mem hμ]
    have hs := w144408 (U := U) hγ (1 - (N.card : ℝ≥0)⁻¹) i μ (fun V m _ => w287704 V m (N.card : ℝ≥0)⁻¹)
      (fun V m j => by simp only [w287704])
    rw [hs]
    have hr := (w119929 H hμ i).2
    have w980622 := w585636 H i hμ
    have w629873 : (N.card : ℝ≥0)⁻¹ ≤ 1 := by
      have := w313773 N H.hk
      rw [← NNReal.coe_le_coe, ← NNReal.coe_lt_coe] at *
      push_cast at *
      linarith [inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) N.card)]
    rw [← NNReal.coe_inj]
    push_cast [NNReal.coe_sub w629873]
    have w709234 : (1 - 2 * (N.card : ℝ)⁻¹) * (w626881 U (w422785 N n ω) i μ : ℝ) = (w441589 N (a - c) i μ : ℝ) := by
      rw [← w474295 N H.hk, ← NNReal.coe_mul, w980622]
    rw [w121574 H i hμ, hr]
    unfold v563031
    push_cast
    linear_combination (-1 : ℝ) * w709234
  · simp [w883580.v036057, Set.indicator_of_notMem hμ]

theorem w258132 (H : w875249 N n a c U ω) (i : ℕ) :
    w883580.v036057 p (w994188 N a c i) = ∑ q ∈ Finset.range n ×ˢ Finset.univ,
      (w422785 N n ω) q.1 q.2 • w883580.v036057 p (w352953 (U q.2) q.1 (N.card : ℝ≥0)⁻¹ i) + w883580.v036057 p ((w705425 N n a c U (w422785 N n ω)) i) := by
  have hγ : ∀ m, n ≤ m → (w422785 N n ω) m = 0 := fun m hm => by
    funext i'
    simp [w422785, not_lt.2 hm]
  funext μ
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hμ : μ ∈ v383305 p
  · simp only [w883580.v036057, Set.indicator_of_mem hμ]
    have hs := w144408 (U := U) hγ (N.card : ℝ≥0)⁻¹ i μ (fun V m _ => w352953 V m (N.card : ℝ≥0)⁻¹)
      (fun V m j => by simp only [w352953])
    rw [hs]
    have e := w356557 H hμ i
    unfold w098111 at e
    rw [← e]
    ring
  · simp [w883580.v036057, Set.indicator_of_notMem hμ]

theorem w243409 (H : w875249 N n a c U ω) (i : ℕ) :
    w883580.v036057 p (w418272 N a c i) + w883580.v036057 p (w994188 N a c i) =
      ∑ v ∈ N, (w883580.v036057 p (a v i) + w883580.v036057 p (c v i)) := by
  funext μ
  simp only [Pi.add_apply, Finset.sum_apply]
  by_cases hμ : μ ∈ v383305 p
  · simp only [w883580.v036057, Set.indicator_of_mem hμ]
    rw [← NNReal.coe_inj]
    push_cast
    rw [w121574 H i hμ, w441818 H i hμ]
    ring
  · simp [w883580.v036057, Set.indicator_of_notMem hμ]

end w883580.Cone.w885806
