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
  obtain ⟨hp, w573381⟩ := w158376 h z
  set p := proj K z
  have h0 : (0 : X) ∈ K := by simpa [w903466.zero_smul'] using hs 0 p hp
  have a0 := w573381 0 h0
  have a2 := w573381 _ (hs 2 p hp)
  rw [v758105 z p, v758105 p 0, v758105 z 0] at a0
  simp only [w986523, w087532] at a0
  rw [v758105 z p, v758105 p, v758105 z, w889675, w659468, w659468,
    w206583] at a2
  push_cast at a2
  have e : w530770 z p = w225675 p ^ 2 := by nlinarith
  refine ⟨e, fun u hu => ?_⟩
  have a := w573381 u hu
  rw [v758105 z p, v758105 p u, v758105 z u, e] at a
  linarith

omit [v767560 X] in
theorem w040662 {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h1 : ∑ i ∈ s, w i = 1)
    (u : X) :
    ∑ i ∈ s, w i * dist u (x i) ^ 2 =
      w225675 u ^ 2 + ∑ i ∈ s, w i * w225675 (x i) ^ 2 - 2 * ∑ i ∈ s, w i * w530770 (x i) u := by
  have e : ∀ i ∈ s, w i * dist u (x i) ^ 2 =
      w i * w225675 u ^ 2 + w i * w225675 (x i) ^ 2 - 2 * (w i * w530770 (x i) u) := fun i _ => by
    rw [v758105, w044525]; ring
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, h1, one_mul]

theorem w142297 [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X)
    (h0 : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) : (∀ u, ∑ i ∈ s, w i * w530770 (x i) u ≤ w530770 (w831868 s w x) u) ∧
      ∑ i ∈ s, w i * w530770 (x i) (w831868 s w x) = w225675 (w831868 s w x) ^ 2 := by
  set b := w831868 s w x
  have w573381 := fun z => w783880 s w x h0 h1 z
  simp only [w040662 s w x h1] at w573381
  have a0 := w573381 0
  have a2 := w573381 ((2 : ℝ≥0) • b)
  simp only [w087532, mul_zero, Finset.sum_const_zero, w986523] at a0
  have e2 : ∑ i ∈ s, w i * w530770 (x i) ((2 : ℝ≥0) • b) = 2 * ∑ i ∈ s, w i * w530770 (x i) b := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [w659468]; push_cast; ring
  rw [e2, v758105, w889675, w126598, w206583] at a2
  rw [v758105, w986523, w468558] at a0
  push_cast at a2
  have e : ∑ i ∈ s, w i * w530770 (x i) b = w225675 b ^ 2 := by nlinarith
  refine ⟨fun u => ?_, e⟩
  have a := w573381 u
  rw [e, v758105, w044525 u b] at a
  linarith

theorem w853980 (x n : X) : w427330 (fun t : ℝ≥0 => t • x) n = w530770 x n := by
  refine Tendsto.limUnder_eq ?_
  have hc : Tendsto (fun t : ℝ≥0 => w530770 x n - w225675 n ^ 2 / (2 * t)) atTop (𝓝 (w530770 x n - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      ((NNReal.tendsto_coe_atTop.mpr tendsto_id).const_mul_atTop two_pos))
  rw [sub_zero] at hc
  refine hc.congr' ((eventually_gt_atTop 0).mono fun t ht => ?_)
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [w903466.zero_smul']
  rw [v758105 n, dist_comm, ← w225675, w889675, w659468, w044525 n x]
  field_simp
  ring

end w357961.w903466.w539883
