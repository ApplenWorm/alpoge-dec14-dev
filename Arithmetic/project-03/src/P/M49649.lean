module

public import P.M17947
public import P.M05482

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w904492
variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w636949 {J : Type} [Fintype J] (x y : J → M.F) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    w281695 (w768039 x) (w768039 y) t = w768039 fun j => w281695 (x j) (y j) t := by
  simp only [w918220 _ _ ht, w025257, w656314]

theorem w717263 (z : M.F) (a : ℝ) (q : ℕ) : w459726 (z.v933416 a) q = (w459726 z q).v933416 a := by
  ext1
  funext b
  simp only [w560912.w328518, w894653, sub_right_comm]

namespace w657597
variable (𝔟 w359321 : w657597 M) {g : Matrix (Fin 2) (Fin 2) K}

theorem w645846 (hg : g.det ≠ 0) (z : M.F) (a : ℝ) (q : ℕ) :
    𝔟.w446744 g (z.v933416 a) q = 𝔟.w446744 g z q + a * 𝔟.v857391 * q := by
  rw [w446744, w446744, w717263, w560912.w129695, w560912.w489059, w322504.w230914, 𝔟.w476950 hg]
  ring

theorem w838609 (hg : g.det ≠ 0) (S : M.Sub Unit) (z : M.F) (q : ℕ) :
    (const S).w446744 g z q = w530770 (w560912.v777704 S) z * q := by
  rw [w446744, w494597 S hg, w103794, w459726, w459726, w075336, w075336, ← Finset.sum_sub_distrib]
  simp [w560912.w129695, w044525 z, mul_comm]

theorem w142708 (q : ℕ) {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (a : ℝ) :
    𝔟.w582301 g q z a ≤ 𝔟.w582301 g q z' a :=
  w322504.w367611.monotone (inf_le_inf_left _ (w096462 fun _ => h _))

theorem w919777 {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (q : ℕ) : 𝔟.w446744 g z q ≤ 𝔟.w446744 g z' q := by
  rw [← sub_nonneg, w962616]
  exact integral_nonneg fun a => sub_nonneg.2 (𝔟.w142708 q h a)

theorem w891151 (w028456 : w359321 ≤ 𝔟) {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (q : ℕ) :
    w359321.w446744 g z' q - w359321.w446744 g z q ≤ 𝔟.w446744 g z' q - 𝔟.w446744 g z q := by
  rw [w962616, w962616]
  refine integral_mono (w359321.w974207 g q z' z) (𝔟.w974207 g q z' z) fun a => ?_
  have le := w919496.w473026 (inf_le_inf_left (𝔟.w324956 g q) ((w096462 fun _ => h _ :
    (w459726 z q).step a ≤ (w459726 z' q).step a))) (w359321.w324956 g q)
  simp only [w919496.rel, inf_right_comm _ _ (w359321.w324956 g q), inf_eq_right.2 (w724590 w028456 g q)] at le
  exact sub_le_sub_iff.2 ((add_comm _ _).trans_le (sub_le_sub_iff.1 le))

theorem w227638 {g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) {a : K}
    (h : g' 0 = a • g 0) (z : M.F) (q : ℕ) : 𝔟.w446744 g' z q = 𝔟.w446744 g z q := by
  have step : ∀ (y : M.F) b, 𝔟.w582301 g' q y b = 𝔟.w582301 g q y b := fun y b =>
    𝔟.w770731 hg hg' h q fun i j hij => y.anti (sub_le_sub_left (Nat.cast_le.2 hij) b)
  simp only [w628424, step]

theorem w266440 {N : w322504.{0} K} (φ : M.tov747052.Hom N.tov747052)
    (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit A) = w322504.w553964 A) (z : M.F) (q : ℕ) :
    (𝔟.hom φ).w446744 g (w322504.w842033 φ hφ z) q = 𝔟.w446744 g z q := by
  have step : ∀ (y : M.F) b, (𝔟.hom φ).w582301 g q (w322504.w842033 φ hφ y) b = 𝔟.w582301 g q y b := fun y b =>
    𝔟.w685026 φ hφ g q fun i => y.step (b - i)
  have zero : (0 : N.F) = w322504.w842033 φ hφ 0 := (w560912.w509320 _ _ _ 0).symm
  simp only [w628424, zero, step]

theorem w489567 (Λ : w143928 K) (s : OnePoint K) (m : ℕ) (z : M.F) (a : ℝ) :
    (𝔟.pull Λ).w582301 (w004295 s) (Λ.q * m) ((Λ.q : ℝ≥0) • z) a =
      ∑ r : Fin Λ.q, 𝔟.w582301 (w004295 (Λ.up 1 s)) m z ((a - (r : ℕ)) / Λ.q) := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  rw [w582301, w496799]
  refine Finset.sum_congr rfl fun r _ => congrArg _ (funext fun j => ?_)
  rw [w560912.w927538 (by exact_mod_cast Λ.q_pos.ne')]
  congr 1
  push_cast
  field_simp
  ring

theorem w083448 (Λ : w143928 K) (s : OnePoint K) (m : ℕ) (z : M.F) :
    (𝔟.pull Λ).w446744 (w004295 s) ((Λ.q : ℝ≥0) • z) (Λ.q * m) =
      Λ.q * (Λ.q * 𝔟.w446744 (w004295 (Λ.up 1 s)) z m) := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  have int := 𝔟.w974207 (w004295 (Λ.up 1 s)) m z 0
  rw [w628424, ← w903466.v171606 (X := M.F) (Λ.q : ℝ≥0)]
  simp only [w489567, ← Finset.sum_sub_distrib]
  rw [integral_finsetSum _ fun (r : Fin Λ.q) _ => (int.comp_div hq).comp_sub_right (r : ℕ),
    Finset.sum_congr rfl fun (r : Fin Λ.q) _ => (integral_sub_right_eq_self (fun a =>
      𝔟.w582301 (w004295 (Λ.up 1 s)) m z (a / Λ.q) - 𝔟.w582301 (w004295 (Λ.up 1 s)) m 0 (a / Λ.q)) (r : ℕ)),
    Measure.integral_comp_div fun a => 𝔟.w582301 (w004295 (Λ.up 1 s)) m z a - 𝔟.w582301 (w004295 (Λ.up 1 s)) m 0 a,
    ← w628424]
  simp

theorem w908084 {N : w322504.{0} K} {𝔠 : w657597 N} {g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hg' : g'.det ≠ 0) {z : M.F} {z' : N.F} {m : ℝ} (h : ∀ q, 𝔠.w446744 g' z' q = 𝔟.w446744 g z q + m * q) :
    𝔠.v748064 g' z' = 𝔟.v748064 g z + m := by
  refine tendsto_nhds_unique (𝔠.w318974 hg' z') (((𝔟.w318974 hg z).add_const m).congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with q hq
  rw [h, add_div, mul_div_cancel_right₀ _ (by positivity)]

theorem w650788 : 𝔟.v857391 ≤ M.v296260 := by
  rw [← 𝔟.w453610 (p := (1, 0)) (by simp)]
  exact w322504.w367611.monotone le_top

end w657597
end w904492
end w357961
