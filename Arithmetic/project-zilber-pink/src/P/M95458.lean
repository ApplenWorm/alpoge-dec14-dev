module

public import P.M65106
import P.M65867

@[expose] public section

open Filter Topology
open scoped NNReal
namespace w357961.w080701.w705737
open w903466 v767560
variable {X : Type*} [MetricSpace X] [w903466 X] [v767560 X] {n n' : X} {x : ℕ → X}

theorem w279664 (o : n ⊞₂ n' = 0) {k : ℕ} (h : ∀ i < k, w478944 n n' (x i)) :
    w478944 n n' (w169990 x k) := by
  induction k with
  | zero => exact w858241 n n'
  | succ k ih => exact w478944.box o (ih fun i hi => h i (by omega)) (h k (by omega))

theorem w080961 (o : n ⊞₂ n' = 0) {k : ℕ} (h : ∀ i < k, w478944 n n' (x i))
    (h0 : ∀ i < k, w530770 n (x i) = 0) : w530770 n (w169990 x k) = 0 := by
  induction k with
  | zero => simp [w169990]
  | succ k ih =>
    rw [w169990, w478944.w772878 o (w279664 o fun i hi => h i (by omega)) (h k (by omega)),
      ih (fun i hi => h i (by omega)) (fun i hi => h0 i (by omega)), h0 k (by omega), add_zero]

theorem w781827 {x' : ℕ → X} {r : ℝ} (o : ∀ i, x i ⊞₂ x' i = 0) (hr : ∀ i, w225675 (x i) = r)
    (h : ∀ i k, i < k → w478944 (x k) (x' k) (x i) ∧ w530770 (x k) (x i) = 0) (k : ℕ) :
    w225675 (w169990 x k) ^ 2 = r ^ 2 * k := by
  induction k with
  | zero => simp [w169990]
  | succ k ih =>
    rw [w169990, w909958, ih, hr, w044525, w080961 (o k) (fun i hi => (h i k hi).1)
      fun i hi => (h i k hi).2]
    push_cast; ring

theorem w436595 (o : n ⊞₂ n' = 0) (h : ∀ i, w478944 n n' (x i)) (k : ℕ) :
    w169990 (fun i => x i ⊞₂ n) k = w169990 x k ⊞₂ (k : ℝ≥0) • n := by
  induction k with
  | zero => simp [w169990]
  | succ k ih =>
    have hb : w478944 n n' (w169990 x k) := w279664 o fun i _ => h i
    rw [w169990, w169990, ih, w478944.w593003 (w586972 o k) o (hb.v391426 k) ((h k).v391426 k) hb
      (h k) ((w216329 o).smul k), Nat.cast_succ, ← w224828, one_smul]

theorem w754974 (c : ℝ≥0) (x : ℕ → X) (k : ℕ) :
    w901257 (fun i => c • x i) k = c • w901257 x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [w901257, ih, w903466.w773943 c _ _ (t := 1 / ((k : ℝ) + 2)) ⟨by positivity,
      div_le_one_of_le₀ (by linarith [k.cast_nonneg (α := ℝ)]) (by positivity)⟩]

theorem w916687 (o : n ⊞₂ n' = 0) (h : ∀ i, w478944 n n' (x i)) {C : ℝ}
    (hC : ∀ k, w225675 (w169990 x k) ^ 2 = C * k) (c : ℝ≥0) :
    Tendsto (w901257 fun i => c • (x i ⊞₂ n)) atTop (𝓝 (c • n)) := by
  have key (k : ℕ) : dist (w901257 (fun i => x i ⊞₂ n) k) n = √(C / ((k : ℝ) + 1)) := by
    rw [w629692, ← w889522, w436595 o h, w658576, smul_smul, Nat.cast_succ,
      inv_mul_cancel₀ (by positivity), one_smul]
    nth_rw 2 [← w305512 n]
    rw [w478944.w933315 o ((w279664 o fun i _ => h i).smul _) (w858241 n n'), ← w225675, w889675,
      ← Real.sqrt_sq (mul_nonneg (NNReal.coe_nonneg _) (w603083 _)), mul_pow, hC]
    congr 1; push_cast; field_simp
  have hm : Tendsto (w901257 fun i => x i ⊞₂ n) atTop (𝓝 n) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [key]
    have h1 : Tendsto (fun k : ℕ => C / ((k : ℝ) + 1)) atTop (𝓝 0) := by
      simpa using (tendsto_add_atTop_iff_nat 1).2 (tendsto_const_div_atTop_nhds_zero_nat C)
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h1
  exact (((w903466.v984805.comp (continuous_const.prodMk continuous_id)).tendsto n).comp
    hm).congr fun k => (w754974 c _ k).symm

end w357961.w080701.w705737
