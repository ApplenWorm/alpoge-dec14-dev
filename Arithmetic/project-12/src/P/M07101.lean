module

public import P.M19347
public import P.M29940

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace w357961.w903466.w539883
open v767560

variable {X : Type*} [MetricSpace X] [w903466 X] [v767560 X]

theorem w303733 {K : Set X} (h : w248633 K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z : X) :
    w530770 z (proj K z) = w225675 (proj K z) ^ 2 ∧ ∀ u ∈ K, w530770 z u ≤ w530770 (proj K z) u := by
  have key : ∀ u ∈ K, w225675 (proj K z) ^ 2 + w530770 z u ≤ w530770 z (proj K z) + w530770 (proj K z) u := fun u hu => by
    have := (w158376 h z).2 u hu
    simp only [v758105] at this
    linarith
  have h₀ := key _ (hs 0 _ (w441289 h z))
  have h₂ := key _ (hs 2 _ (w441289 h z))
  simp only [w659468, w206583, NNReal.coe_zero, NNReal.coe_ofNat] at h₀ h₂
  exact ⟨by linarith, fun u hu => by linarith [key u hu]⟩

omit [v767560 X] in
theorem w040662 {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h1 : ∑ i ∈ s, w i = 1) (u : X) :
    ∑ i ∈ s, w i * dist u (x i) ^ 2 =
      w225675 u ^ 2 + ∑ i ∈ s, w i * w225675 (x i) ^ 2 - 2 * ∑ i ∈ s, w i * w530770 (x i) u := by
  rw [← one_mul (w225675 u ^ 2), ← h1, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [v758105, w044525]; ring

theorem w142297 [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) : (∀ u, ∑ i ∈ s, w i * w530770 (x i) u ≤ w530770 (w831868 s w x) u) ∧
      ∑ i ∈ s, w i * w530770 (x i) (w831868 s w x) = w225675 (w831868 s w x) ^ 2 := by
  have key : ∀ u, w225675 (w831868 s w x) ^ 2 + ∑ i ∈ s, w i * w530770 (x i) u ≤
      ∑ i ∈ s, w i * w530770 (x i) (w831868 s w x) + w530770 (w831868 s w x) u := fun u => by
    have := w783880 s w x h0 h1 u
    rw [w040662 s w x h1, w040662 s w x h1, v758105, w044525 u] at this
    linarith
  have hsum : ∀ a : ℝ≥0, ∑ i ∈ s, w i * w530770 (x i) (a • w831868 s w x) = a * ∑ i ∈ s, w i * w530770 (x i) (w831868 s w x) :=
    fun a => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [w659468]; ring
  have h₀ := key ((0 : ℝ≥0) • w831868 s w x)
  have h₂ := key ((2 : ℝ≥0) • w831868 s w x)
  rw [hsum, w659468, w206583] at h₀ h₂
  rw [NNReal.coe_zero] at h₀
  rw [NNReal.coe_ofNat] at h₂
  exact ⟨fun u => by linarith [key u], by linarith⟩

theorem w853980 (x n : X) : w427330 (fun t : ℝ≥0 => t • x) n = w530770 x n := by
  refine Tendsto.limUnder_eq ?_
  have h₁ : Tendsto (fun t : ℝ≥0 => w530770 x n - w225675 n ^ 2 / 2 / (t : ℝ)) atTop (𝓝 (w530770 x n - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id))
  rw [sub_zero] at h₁
  refine h₁.congr' ((eventually_gt_atTop 0).mono fun t ht => ?_)
  have ht' : (t : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 ht.ne'
  simp only [v758105, zero_smul', w986523, w468558, w659468, w044525 n x]
  field_simp
  ring

end w357961.w903466.w539883
