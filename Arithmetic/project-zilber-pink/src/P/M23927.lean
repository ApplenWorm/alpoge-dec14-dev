module
public import P.M42578
public import P.M37276
public import P.M84783

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.v589840
open w357961 w357961.w080701 w357961.w560388 Classical

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

def w483544 (A : ι → ℕ → ℝ → ℝ≥0) (x : ι → OnePoint (ZMod p)) (v : OnePoint (ZMod p)) : ℕ → ℝ → ℝ≥0 :=
  fun m μ => ∑ i, if x i = v then A i m μ else 0

private theorem w992571 {N : Finset (OnePoint (ZMod p))} {ω ω' : OnePoint (ZMod p) → ℝ≥0}
    (h : ∀ v ∈ N, ω v = ω' v) : w322081 N ω = w322081 N ω' := by
  have hl := w780836 N ω ω'
  have h0 : ∑ v ∈ N, |(ω v : ℝ) - ω' v| = 0 := Finset.sum_eq_zero fun v w573381 => by simp [h v w573381]
  rw [h0] at hl
  exact NNReal.coe_injective (sub_eq_zero.mp (abs_nonpos_iff.mp hl))

private theorem w364148 (N : Finset (OnePoint (ZMod p))) :
    Continuous fun ω : OnePoint (ZMod p) → ℝ≥0 => w322081 N ω := by
  refine (LipschitzWith.of_dist_le_mul (K := (N.card : ℝ≥0)) fun ω ω' => ?_).continuous
  rw [NNReal.dist_eq]
  calc |(w322081 N ω : ℝ) - w322081 N ω'| ≤ ∑ v ∈ N, |(ω v : ℝ) - ω' v| := w780836 N ω ω'
    _ ≤ ∑ v ∈ N, dist ω ω' := Finset.sum_le_sum fun v _ => by
        rw [← NNReal.dist_eq]; exact dist_le_pi_dist ω ω' v
    _ = (N.card : ℝ≥0) * dist ω ω' := by simp

private theorem w752263 (N : Finset (OnePoint (ZMod p))) (g : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (m : ℕ) (hg : ∀ v, Measurable (g v m)) : Measurable fun μ => w883580.Cone.w975879 N g m μ := by
  unfold w883580.Cone.w975879
  exact measurable_real_toNNReal.mul ((w364148 N).measurable.comp
    (measurable_pi_iff.mpr fun v => (hg v).div measurable_real_toNNReal))

private theorem w251014 (N : Finset (OnePoint (ZMod p))) (g : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (m : ℕ) (hg : ∀ v, Measurable (g v m)) : Measurable fun μ => w883580.Cone.w441589 N g m μ := by
  unfold w883580.Cone.w441589
  refine measurable_real_toNNReal.comp ((Finset.measurable_sum _ fun v _ => ?_).sub
    (measurable_const.mul measurable_id))
  exact (measurable_const.mul ((hg v).coe_nnreal_real.min measurable_id)).sub (hg v).coe_nnreal_real

private theorem w737706 (d : ι → ℝ≥0) (c : ℝ≥0) (x : ι → OnePoint (ZMod p)) :
    push (fun i => d i / c) x = fun v => (∑ i, if x i = v then d i else 0) / c := by
  funext v
  simp only [push, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

private theorem w514695 (d : ι → ℝ≥0) {μ : ℝ} (hμ : 0 < μ) (x : ι → OnePoint (ZMod p)) :
    (w883580.Cone.w975879 (w690952 x) (fun v _ _ => ∑ i, if x i = v then d i else 0) 0 μ : ℝ) ^ 2 -
        (w883580.Cone.w441589 (w690952 x) (fun v _ _ => ∑ i, if x i = v then d i else 0) 0 μ : ℝ) ^ 2 =
      μ ^ 2 * w336717 (fun i => d i / μ.toNNReal) x := by
  have w104093 : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ hμ.le
  have h1 : (w883580.Cone.w975879 (w690952 x) (fun v _ _ => ∑ i, if x i = v then d i else 0) 0 μ : ℝ) =
      μ * w322081 (w690952 x) (push (fun i => d i / μ.toNNReal) x) := by
    simp only [w883580.Cone.w975879, w737706, NNReal.coe_mul, w104093]
  have h2 : (w883580.Cone.w441589 (w690952 x) (fun v _ _ => ∑ i, if x i = v then d i else 0) 0 μ : ℝ) =
      μ * max (w387250 (w690952 x) (push (fun i => d i / μ.toNNReal) x)) 0 := by
    simp only [w883580.Cone.w441589, w387250, w737706, NNReal.coe_div, w104093, Real.coe_toNNReal']
    rw [mul_max_of_nonneg _ _ hμ.le, mul_zero, mul_sub, Finset.mul_sum]
    congr 2
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [mul_sub, ← mul_assoc, mul_comm μ 2, mul_assoc, mul_comm μ (min _ _), min_mul_of_nonneg _ _ hμ.le,
        div_mul_cancel₀ _ hμ.ne', one_mul, mul_div_cancel₀ _ hμ.ne']
    · ring
  rw [h1, h2, w336717]
  ring

private theorem w100138 (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) :
    ∑ v ∈ w690952 x, push w x v = ∑ i, w i := by
  simp only [push]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq]
  simp [w690952]

private theorem w387113 (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) : w336717 w x ≤ (∑ i, (w i : ℝ)) ^ 2 := by
  have hD : (w322081 (w690952 x) (push w x) : ℝ) ≤ ∑ i, (w i : ℝ) := by
    have h := w442408 (w690952 x) (push w x)
    rw [w100138] at h
    exact_mod_cast h
  have h0 : (0 : ℝ) ≤ w322081 (w690952 x) (push w x) := NNReal.coe_nonneg _
  unfold w336717
  nlinarith [sq_nonneg (max (w387250 (w690952 x) (push w x)) 0)]

variable {T : ι → Type} [∀ i, Fintype (T i)] (cls : ∀ i, T i → OnePoint (ZMod p)) (π : ∀ i, T i → ℝ≥0)

theorem w646713 (hπ : ∀ i, ∑ t, π i t = 1) {ρ : ℝ}
    (w401770 : 0 ≤ ρ)
    (hρ : ∀ i v, ∑ t, (if cls i t = v then (π i t : ℝ) else 0) ≤ ρ) (d : ι → ℝ≥0) {μ t l : ℝ} (hμ : 1 ≤ μ)
    (hμp : μ < p) (hd : ∀ i, (d i : ℝ) ≤ t) (hl : ∑ i, (d i : ℝ) ≤ l) (w159769 : l ≤ 2 * p) :
    ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) *
        (if Function.Injective (fun j => cls j (τ j)) then
          ((w883580.Cone.w975879 (w690952 fun j => cls j (τ j))
              (fun v _ _ => ∑ i, if cls i (τ i) = v then d i else 0) 0 μ : ℝ) ^ 2 -
            (w883580.Cone.w441589 (w690952 fun j => cls j (τ j))
              (fun v _ _ => ∑ i, if cls i (τ i) = v then d i else 0) 0 μ : ℝ) ^ 2) else 0) ≤
      t ^ 2 + (Fintype.card ι : ℝ) ^ 2 + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * l ^ 2 := by
  have hμ0 : 0 < μ := by linarith
  have w104093 : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ hμ0.le
  set w : ι → ℝ≥0 := fun i => d i / μ.toNNReal with hw
  have hwc : ∀ i, (w i : ℝ) = d i / μ := fun i => by simp [hw, w104093]
  have hsum : ∑ i, (w i : ℝ) = (∑ i, (d i : ℝ)) / μ := by simp only [hwc, Finset.sum_div]
  have hS0 : 0 ≤ ∑ i, (d i : ℝ) := Finset.sum_nonneg fun i _ => (d i).2
  have ha : ∀ i, (w i : ℝ) ≤ t / μ := fun i => by rw [hwc]; exact div_le_div_of_nonneg_right (hd i) hμ0.le
  have w976298 : ∑ i, (w i : ℝ) ≤ 2 * p := by
    rw [hsum]; exact (div_le_self hS0 hμ).trans (hl.trans w159769)
  have w850081 := w344747 w cls π hπ hρ ha w976298
  have hk : (0 : ℝ) ≤ ((Fintype.card ι : ℝ) ^ 2 + 2) := by positivity
  calc _ ≤ ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) * (μ ^ 2 * w336717 w fun j => cls j (τ j)) := by
        refine Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left ?_
          (Finset.prod_nonneg fun j _ => (π j (τ j)).2)
        rw [w514695 d hμ0]
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (sq_nonneg _) (w810437 w _)
    _ = μ ^ 2 * ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) * w336717 w fun j => cls j (τ j) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ => by ring
    _ ≤ μ ^ 2 * ((t / μ) ^ 2 + ((Fintype.card ι : ℝ) / p) ^ 2 +
          ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * (∑ i, (w i : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left w850081 (sq_nonneg _)
    _ = t ^ 2 + (μ / p) ^ 2 * (Fintype.card ι : ℝ) ^ 2 +
          ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * (∑ i, (d i : ℝ)) ^ 2 := by
        rw [hsum]; field_simp
    _ ≤ t ^ 2 + 1 * (Fintype.card ι : ℝ) ^ 2 + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * l ^ 2 := by
        have hp0 : (0 : ℝ) < p := by linarith
        have h1 : (μ / p) ^ 2 ≤ 1 := by
          rw [div_pow, div_le_one (by positivity)]
          exact pow_le_pow_left₀ hμ0.le hμp.le 2
        have h2 : (∑ i, (d i : ℝ)) ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ hS0 hl 2
        gcongr
    _ = _ := by ring

theorem w939810 (hπ : ∀ i, ∑ t, π i t = 1) {ρ : ℝ}
    (w401770 : 0 ≤ ρ)
    (hρ : ∀ i v, ∑ t, (if cls i t = v then (π i t : ℝ) else 0) ≤ ρ) (n : ℕ) (A C : ι → ℕ → ℝ → ℝ≥0)
    (hA : ∀ i m, Measurable (A i m)) (hC : ∀ i m, Measurable (C i m)) (w743437 : ∀ μ ∈ v383305 p, 1 ≤ μ ∧ μ < p)
    {t l : ℝ} (hd : ∀ i m, ∀ μ ∈ v383305 p, ((A i m μ - C i m μ : ℝ≥0) : ℝ) ≤ t)
    (hl : ∀ m, ∀ μ ∈ v383305 p, ∑ i, ((A i m μ - C i m μ : ℝ≥0) : ℝ) ≤ l) (w159769 : l ≤ 2 * p) :
    ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) *
        (if Function.Injective (fun j => cls j (τ j)) then
          w883580.Cone.w401640 p n (w690952 fun j => cls j (τ j)) (w483544 A fun j => cls j (τ j))
            (w483544 C fun j => cls j (τ j)) else 0) ≤
      (1 / 2) * n * Real.log p * (t ^ 2 + (Fintype.card ι : ℝ) ^ 2 + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * l ^ 2) := by
  have w511517 : MeasurableSet (v383305 p) := (show MeasurableSet (v383305 p) from measurableSet_Ioo)
  have hfin : IsFiniteMeasure (w099946 p) := w548934
  set K := t ^ 2 + (Fintype.card ι : ℝ) ^ 2 + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * l ^ 2 with hK
  set F : ℕ → (ι → OnePoint (ZMod p)) → ℝ → ℝ := fun m x μ =>
    (w883580.Cone.w975879 (w690952 x) (w483544 A x - w483544 C x) m μ : ℝ) ^ 2 -
      (w883580.Cone.w441589 (w690952 x) (w483544 A x - w483544 C x) m μ : ℝ) ^ 2 with w517647
  have w613851 : ∀ x, w883580.Cone.w401640 p n (w690952 x) (w483544 A x) (w483544 C x) =
      (1 / 2) * ∑ m ∈ Finset.range n, ∫ μ in v383305 p, F m x μ ∂w099946 p := fun x => rfl
  have hsub : ∀ x : ι → OnePoint (ZMod p), Function.Injective x → ∀ m μ, ∀ v ∈ w690952 x,
      (w483544 A x - w483544 C x) v m μ = ∑ i, if x i = v then (A i m μ - C i m μ) else 0 := by
    intro x hx m μ v w573381
    obtain ⟨i0, -, rfl⟩ := Finset.mem_image.mp w573381
    have w313712 : ∀ f : ι → ℝ≥0, (∑ i, if x i = x i0 then f i else 0) = f i0 := fun f => by
      rw [Finset.sum_eq_single i0 (fun b _ hb => by simp [hx.ne hb]) (fun h => absurd (Finset.mem_univ _) h)]
      simp
    simp only [Pi.sub_apply, w483544]
    rw [w313712 (fun i => A i m μ), w313712 (fun i => C i m μ), w313712 (fun i => A i m μ - C i m μ)]
  have hgs : ∀ x : ι → OnePoint (ZMod p), Function.Injective x → ∀ m μ,
      w883580.Cone.w975879 (w690952 x) (w483544 A x - w483544 C x) m μ =
        w883580.Cone.w975879 (w690952 x) (fun v _ _ => ∑ i, if x i = v then (A i m μ - C i m μ) else 0) 0 μ := by
    intro x hx m μ
    unfold w883580.Cone.w975879
    congr 1
    exact w992571 fun v w573381 => by simp only [hsub x hx m μ v w573381]
  have hgi : ∀ x : ι → OnePoint (ZMod p), Function.Injective x → ∀ m μ,
      w883580.Cone.w441589 (w690952 x) (w483544 A x - w483544 C x) m μ =
        w883580.Cone.w441589 (w690952 x) (fun v _ _ => ∑ i, if x i = v then (A i m μ - C i m μ) else 0) 0 μ := by
    intro x hx m μ
    unfold w883580.Cone.w441589
    congr 2
    exact Finset.sum_congr rfl fun v w573381 => by rw [hsub x hx m μ v w573381]
  have w830454 : ∀ (x : ι → OnePoint (ZMod p)) (m : ℕ) (v : OnePoint (ZMod p)), Measurable ((w483544 A x - w483544 C x) v m) := by
    intro x m v
    have hP : ∀ B : ι → ℕ → ℝ → ℝ≥0, (∀ i m, Measurable (B i m)) → Measurable (w483544 B x v m) := by
      intro B hB
      unfold w483544
      exact Finset.measurable_sum _ fun i _ => by by_cases h : x i = v <;> simp [h, hB i m]
    exact (hP A hA).sub (hP C hC)
  have w827690 : ∀ (m : ℕ) (x : ι → OnePoint (ZMod p)), Function.Injective x → Integrable (F m x) ((w099946 p).restrict (v383305 p)) := by
    intro m x hx
    refine (integrable_const (l ^ 2)).mono' ?_ ?_
    · exact (((w752263 _ _ m (w830454 x m)).coe_nnreal_real.pow_const 2).sub
        ((w251014 _ _ m (w830454 x m)).coe_nnreal_real.pow_const 2)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem w511517] with μ hμ
      have hμ0 : 0 < μ := by linarith [(w743437 μ hμ).1]
      have w104093 : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ hμ0.le
      simp only [w517647]
      rw [hgs x hx m μ, hgi x hx m μ, w514695 (fun i => A i m μ - C i m μ) hμ0 x, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (sq_nonneg _) (w810437 _ _))]
      calc
        _ ≤ μ ^ 2 * (∑ i, (((A i m μ - C i m μ) / μ.toNNReal : ℝ≥0) : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left (w387113 _ x) (sq_nonneg _)
        _ = (∑ i, ((A i m μ - C i m μ : ℝ≥0) : ℝ)) ^ 2 := by
          simp only [NNReal.coe_div, w104093, ← Finset.sum_div]
          field_simp
        _ ≤ l ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => NNReal.coe_nonneg _) (hl m μ hμ) 2
  have hInt : ∀ m (τ : ∀ j, T j), Integrable (fun μ => (∏ j, (π j (τ j) : ℝ)) *
      (if Function.Injective (fun j => cls j (τ j)) then F m (fun j => cls j (τ j)) μ else 0))
      ((w099946 p).restrict (v383305 p)) := by
    intro m τ
    by_cases hinj : Function.Injective (fun j => cls j (τ j))
    · simp only [hinj, if_true]
      exact (w827690 m _ hinj).const_mul _
    · simp only [hinj, if_false, mul_zero]
      exact integrable_zero _ _ _
  have w586911 : ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) *
        (if Function.Injective (fun j => cls j (τ j)) then
          w883580.Cone.w401640 p n (w690952 fun j => cls j (τ j)) (w483544 A fun j => cls j (τ j))
            (w483544 C fun j => cls j (τ j)) else 0) =
      (1 / 2) * ∑ m ∈ Finset.range n, ∫ μ in v383305 p, (∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) *
        (if Function.Injective (fun j => cls j (τ j)) then F m (fun j => cls j (τ j)) μ else 0)) ∂w099946 p := by
    have e1 : ∀ m ∈ Finset.range n, (∫ μ in v383305 p, (∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) *
        (if Function.Injective (fun j => cls j (τ j)) then F m (fun j => cls j (τ j)) μ else 0)) ∂w099946 p) =
        ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) * (if Function.Injective (fun j => cls j (τ j)) then
          (∫ μ in v383305 p, F m (fun j => cls j (τ j)) μ ∂w099946 p) else 0) := by
      intro m _
      rw [integral_finset_sum _ fun τ _ => hInt m τ]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [integral_const_mul]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl e1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [w613851]
    split_ifs
    · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    · simp
  have hK0 : 0 ≤ K := by positivity
  have w749115 : (w099946 p).real (v383305 p) ≤ Real.log p :=
    (measureReal_mono (Set.subset_univ _)).trans_eq w955577
  rw [w586911]
  calc
    _ ≤ (1 / 2) * ∑ m ∈ Finset.range n, (∫ _ in v383305 p, K ∂w099946 p) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (by norm_num)
      refine integral_mono_ae (integrable_finset_sum _ fun τ _ => hInt m τ) (integrable_const K) ?_
      filter_upwards [ae_restrict_mem w511517] with μ hμ
      obtain ⟨h1, h2⟩ := w743437 μ hμ
      refine le_of_eq_of_le ?_ (w646713 cls π hπ w401770 hρ (fun i => A i m μ - C i m μ) h1 h2
        (fun i => hd i m μ hμ) (hl m μ hμ) w159769)
      refine Finset.sum_congr rfl fun τ _ => ?_
      split_ifs with hinj
      · simp only [w517647]
        rw [hgs _ hinj, hgi _ hinj]
      · rfl
    _ = (1 / 2) * n * ((w099946 p).real (v383305 p) * K) := by
      simp only [setIntegral_const, smul_eq_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    _ ≤ (1 / 2) * n * (Real.log p * K) := by gcongr
    _ = _ := by ring

end w883580.v589840
