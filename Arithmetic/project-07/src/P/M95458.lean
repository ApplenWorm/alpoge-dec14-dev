module

public import P.M65106
import P.M65867

@[expose] public section

open Filter Topology
open scoped NNReal
namespace w357961.w080701.w705737
open w903466 v767560
variable {X : Type*} [MetricSpace X] [w903466 X] [v767560 X] {n n' : X} {x : ℕ → X}

theorem w279664 (o : n ⊞₂ n' = 0) {k : ℕ} (h : ∀ i < k, w478944 n n' (x i)) : w478944 n n' (w169990 x k) := by
  induction k with
  | zero => exact w858241 n n'
  | succ k ih => exact w478944.box o (ih fun i hi => h i (by omega)) (h k (by omega))

theorem w080961 (o : n ⊞₂ n' = 0) {k : ℕ} (h : ∀ i < k, w478944 n n' (x i)) (h0 : ∀ i < k, w530770 n (x i) = 0) :
    w530770 n (w169990 x k) = 0 := by
  induction k with
  | zero => exact w087532 n
  | succ k ih =>
    rw [w169990, w478944.w772878 o (w279664 o fun i hi => h i (by omega)) (h k (by omega)),
      ih (fun i hi => h i (by omega)) fun i hi => h0 i (by omega), h0 k (by omega), add_zero]

theorem w781827 {x' : ℕ → X} {r : ℝ} (o : ∀ i, x i ⊞₂ x' i = 0) (hr : ∀ i, w225675 (x i) = r)
    (h : ∀ i k, i < k → w478944 (x k) (x' k) (x i) ∧ w530770 (x k) (x i) = 0) (k : ℕ) : w225675 (w169990 x k) ^ 2 = r ^ 2 * k := by
  induction k with
  | zero => simp [w169990]
  | succ k ih =>
    rw [w169990, w909958, ih, hr, w044525,
      w080961 (o k) (fun i hi => (h i k hi).1) fun i hi => (h i k hi).2]
    push_cast
    ring

theorem w436595 (o : n ⊞₂ n' = 0) (h : ∀ i, w478944 n n' (x i)) (k : ℕ) :
    w169990 (fun i => x i ⊞₂ n) k = w169990 x k ⊞₂ (k : ℝ≥0) • n := by
  induction k with
  | zero => simp [w169990]
  | succ k ih =>
    have w403448 := w279664 o fun i (_ : i < k) => h i
    rw [w169990, w169990, ih, w478944.w593003 (w586972 o k) o (w403448.v391426 k) ((h k).v391426 k) w403448 (h k)
      ((w216329 o).smul k), Nat.cast_succ, ← w224828, one_smul]

theorem w754974 (c : ℝ≥0) (x : ℕ → X) (k : ℕ) : w901257 (fun i => c • x i) k = c • w901257 x k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [w901257, w901257, ih, w903466.w773943 _ _ _ ⟨by positivity, by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]⟩]

theorem w916687 (o : n ⊞₂ n' = 0) (h : ∀ i, w478944 n n' (x i)) {C : ℝ}
    (hC : ∀ k, w225675 (w169990 x k) ^ 2 = C * k) (c : ℝ≥0) :
    Tendsto (w901257 fun i => c • (x i ⊞₂ n)) atTop (𝓝 (c • n)) := by
  have mean : ∀ k, w901257 (fun i => x i ⊞₂ n) k = n ⊞₂ w901257 x k := fun k => by
    rw [w629692, w629692, ← w889522, ← w889522, w436595 o h, w658576, w661912, smul_smul,
      Nat.cast_succ, inv_mul_cancel₀ (by positivity), one_smul]
  have w919816 : ∀ k, w225675 (w901257 x k) = √(C * (1 / (k + 1))) := fun k => by
    have := hC (k + 1)
    rw [w188964, w889675] at this
    push_cast at this
    refine ((Real.sqrt_eq_iff_eq_sq ?_ (w603083 _)).2 ?_).symm
    · have : 0 ≤ C := by simpa using (sq_nonneg _).trans_eq (hC 1)
      positivity
    · field_simp
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have lim : Tendsto (w901257 fun i => x i ⊞₂ n) atTop (𝓝 n) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [mean, dist_comm _ n, w809199, w919816]
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C).sqrt
  simp only [funext (w754974 c _)]
  exact (w903466.v984805.tendsto (c, n)).comp (tendsto_const_nhds.prodMk_nhds lim)

end w357961.w080701.w705737
