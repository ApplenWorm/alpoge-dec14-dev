module

public import P.M98531
public import P.M95519
public import P.M07387
public import P.M00188

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w904492
variable {K : Type} [Field K] {M : w322504.{0} K}

private theorem w410461 {f f' : ℝ → ℝ} (hf : Integrable f) (R : ℝ) (low : ∀ a ≤ R, f' a = f a)
    (high : ∀ a > R, f' a = f (a - 1)) : ∫ a, f' a = (∫ a, f a) + ∫ a in (R - 1)..R, f a := by
  have e : f' = fun a => (Set.Iic R).indicator f a + (Set.Ioi (R - 1)).indicator f (a - 1) := funext fun a => by
    rcases le_or_gt a R with h | h
    · rw [Set.indicator_of_mem (Set.mem_Iic.2 h), Set.indicator_of_notMem (by simpa using h), low a h, add_zero]
    · rw [Set.indicator_of_notMem (by simpa using h), Set.indicator_of_mem (by simpa using h), high a h, zero_add]
  rw [e, integral_add (hf.indicator measurableSet_Iic) ((hf.indicator measurableSet_Ioi).comp_sub_right 1),
    integral_sub_right_eq_self ((Set.Ioi (R - 1)).indicator f) 1, integral_indicator measurableSet_Iic,
    integral_indicator measurableSet_Ioi,
    ← intervalIntegral.integral_Iic_add_Ioi (b := R - 1) hf.integrableOn hf.integrableOn,
    ← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn]
  ring

private theorem w485164 {c : ℕ → ℝ} {N : ℕ} {m : ℝ} (h : ∀ q ≥ N, c (q + 1) = c q + m) :
    Tendsto (fun q : ℕ => c q / q) atTop (𝓝 m) := by
  have lin : ∀ q ≥ N, c q = c N - N * m + q * m := fun q hq => by
    induction q, hq using Nat.le_induction with
    | base => ring
    | succ q hq ih => rw [h q hq, ih]; push_cast; ring
  have lim := (tendsto_const_div_atTop_nhds_zero_nat (c N - N * m)).add_const m
  rw [zero_add] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with q hq h0
  have : (q : ℝ) ≠ 0 := by positivity
  rw [lin q hq]
  field_simp

private theorem w807269 {c : ℕ → ℝ}
    (h : ∀ ε > 0, ∃ (c' : ℕ → ℝ) (m : ℝ), Tendsto c' atTop (𝓝 m) ∧ ∀ q, |c q - c' q| ≤ ε) :
    ∃ m, Tendsto c atTop (𝓝 m) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨c', m, lim, w305471⟩ := h (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 lim.cauchySeq (ε / 3) (by positivity)
  refine ⟨N, fun q hq => ?_⟩
  have h₁ := abs_le.1 (w305471 q)
  have h₂ := abs_le.1 (w305471 N)
  have h₃ := abs_lt.1 (hN q hq)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]

section
variable {J : Type} [Fintype J]
theorem w758528 (x y : J → M.F) : dist (w768039 x) (w768039 y) ^ 2 = ∑ j, dist (x j) (y j) ^ 2 := by
  simp only [v758105, ← w206583, w075336, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

theorem w103794 (S : J → M.Sub Unit) : w560912.v777704 (w264436 S) = w768039 fun j => w560912.v777704 (S j) := by
  ext1
  funext a
  change _ = w264436 fun j => (w560912.v777704 (S j)).step a
  simp only [w560912.w340612]
  split_ifs
  exacts [w800802.symm, rfl, w738055.symm]
end

theorem w894653 (z : M.F) (q : ℕ) (a : ℝ) : (w459726 z q).step a = w264436 fun i : Fin q => z.step (a - (i : ℕ)) := rfl

theorem w738349 (z z' : M.F) (q : ℕ) : dist (w459726 z q) (w459726 z' q) = √q * dist z z' := by
  rw [← Real.sqrt_sq dist_nonneg, w459726, w459726, w758528]
  simp [w560912.w600814]

theorem w093234 {z : M.F} {R : ℕ} (h : w327685 z R) : z.v804745 R where
  low a ha := top_le_iff.1 (h.2.1 ▸ z.anti ha)
  high a ha := by
    rw [h.1 a, ← le_bot_iff, ← h.2.2]
    refine z.anti ?_
    have : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
    exact_mod_cast this

namespace w657597
variable (𝔟 : w657597 M) {g : Matrix (Fin 2) (Fin 2) K}

def w446744 (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (q : ℕ) : ℝ :=
  w530770 (w459726 z q) (w560912.v777704 (𝔟.w324956 g q)) - w530770 (w459726 (0 : M.F) q) (w560912.v777704 (𝔟.w324956 g q))

def w582301 (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (z : M.F) (a : ℝ) : ℝ := 𝔟.w545655 g q fun i => z.step (a - i)

theorem w974207 (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (z z' : M.F) :
    Integrable fun a => 𝔟.w582301 g q z a - 𝔟.w582301 g q z' a := by
  have := (w560912.w164374 (𝔟.w324956 g q) (w459726 z q)).sub
    (w560912.w164374 (𝔟.w324956 g q) (w459726 z' q))
  exact this.congr (.of_forall fun a => sub_sub_sub_cancel_right _ _ _)

theorem w962616 (g : Matrix (Fin 2) (Fin 2) K) (z z' : M.F) (q : ℕ) :
    𝔟.w446744 g z q - 𝔟.w446744 g z' q = ∫ a, (𝔟.w582301 g q z a - 𝔟.w582301 g q z' a) := by
  rw [w446744, w446744, sub_sub_sub_cancel_right, w044525, w044525 (w459726 z' q), w560912.w881173,
    w560912.w881173, ← integral_sub (w560912.w164374 _ _) (w560912.w164374 _ _)]
  exact integral_congr_ae (.of_forall fun a => sub_sub_sub_cancel_right _ _ _)

theorem w314344 (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : 𝔟.w446744 g 0 q = 0 := sub_self _

theorem w628424 (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (q : ℕ) :
    𝔟.w446744 g z q = ∫ a, (𝔟.w582301 g q z a - 𝔟.w582301 g q 0 a) := by
  rw [← w962616, w314344, sub_zero]

variable (hg : g.det ≠ 0)
include hg

theorem w822140 {z : M.F} {R : ℝ} (hz : z.v804745 R) {q : ℕ} {a : ℝ} (h : a ≤ q - R) (n : ℕ) :
    𝔟.w582301 g (q + n) z a = 𝔟.w582301 g q z a + n * 𝔟.v857391 :=
  𝔟.w790136 hg (fun i hi => hz.low _ (by linarith [(Nat.cast_le (α := ℝ)).2 hi])) n

theorem w617606 {z : M.F} {R : ℝ} (hz : z.v804745 R) (q : ℕ) {a : ℝ} (h : R < a) :
    𝔟.w582301 g (q + 1) z a = 𝔟.w582301 g q z (a - 1) := by
  rw [w582301, 𝔟.w852811 hg (hz.high _ (by simpa using h)), w582301]
  simp only [Nat.cast_succ, sub_sub, add_comm]

theorem w218845 {R : ℕ} {a : ℝ} (h : a ∈ Set.Ioc (R - 1 : ℝ) R) : 𝔟.w582301 g (2 * R) 0 a = R * 𝔟.v857391 := by
  have bot : ∀ i < R, (0 : M.F).step (a - i) = ⊥ := fun i hi => by
    have : (i : ℝ) + 1 ≤ R := by exact_mod_cast hi
    exact w560912.w185575 (by linarith [h.1])
  have top := 𝔟.w790136 hg (q := 0) (X := fun i => (0 : M.F).step (a - (i + R : ℕ)))
    (fun i _ => w560912.w747297 (by push_cast; linarith [h.2, i.cast_nonneg (α := ℝ)])) R
  rw [w719003, zero_add, zero_add] at top
  rw [two_mul, w582301, 𝔟.w731695 hg R bot, top]

theorem w568290 {z : M.F} {R : ℕ} (hz : z.v804745 R) {q : ℕ} (hq : 2 * R ≤ q) : 𝔟.w446744 g z (q + 1) =
    𝔟.w446744 g z q + ∫ a in (R - 1 : ℝ)..R, (𝔟.w582301 g (2 * R) z a - R * 𝔟.v857391) := by
  have h0 : (0 : M.F).v804745 R := w560912.w072133.mono R.cast_nonneg
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [w628424, w628424, w410461 (𝔟.w974207 g (2 * R + n) z 0) R]
  · congr 1
    refine intervalIntegral.integral_congr_ae (.of_forall fun a ha => ?_)
    rw [Set.uIoc_of_le (by linarith)] at ha
    have le : a ≤ (2 * R : ℕ) - R := by push_cast; linarith [ha.2]
    rw [𝔟.w822140 hg hz le, 𝔟.w822140 hg h0 le, 𝔟.w218845 hg ha]
    ring
  · intro a ha
    have le : a ≤ (2 * R + n : ℕ) - R := by push_cast; linarith [n.cast_nonneg (α := ℝ)]
    rw [𝔟.w822140 hg hz le, 𝔟.w822140 hg h0 le]
    ring
  · intro a ha
    rw [𝔟.w617606 hg hz _ ha, 𝔟.w617606 hg h0 _ ha]

theorem w308309 (z z' : M.F) (q : ℕ) :
    |𝔟.w446744 g z q / q - 𝔟.w446744 g z' q / q| ≤ √𝔟.v857391 * dist z z' := by
  rcases q.eq_zero_or_pos with rfl | hq
  · simp only [Nat.cast_zero, div_zero, sub_zero, abs_zero]
    positivity
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h := w366186 (w560912.v777704 (𝔟.w324956 g q)) (w459726 z q) (w459726 z' q)
  rw [← Real.sqrt_sq (w603083 _), w560912.w626534, w322504.w230914, 𝔟.w476950 hg, w738349,
    Real.sqrt_mul hq'.le, mul_mul_mul_comm, Real.mul_self_sqrt hq'.le] at h
  rw [← sub_div, abs_div, abs_of_pos hq', div_le_iff₀' hq', w446744, w446744, sub_sub_sub_cancel_right, w044525,
    w044525 (w459726 z' q)]
  exact h

theorem w253814 {z : M.F} {R : ℕ} (hz : z.v804745 R) : Tendsto (fun q : ℕ => 𝔟.w446744 g z q / q)
    atTop (𝓝 (∫ a in (R - 1 : ℝ)..R, (𝔟.w582301 g (2 * R) z a - R * 𝔟.v857391))) :=
  w485164 fun _ hq => 𝔟.w568290 hg hz hq

theorem w318974 (z : M.F) : Tendsto (fun q : ℕ => 𝔟.w446744 g z q / q) atTop (𝓝 (𝔟.v748064 g z)) := by
  refine tendsto_nhds_limUnder (w807269 fun ε hε => ?_)
  have lim := (w560912.w829514 z).const_mul √𝔟.v857391
  rw [mul_zero] at lim
  obtain ⟨n, hn⟩ := (lim.eventually_lt_const hε).exists
  exact ⟨_, _, 𝔟.w253814 hg (R := n) (w560912.w750666 z n),
    fun q => (𝔟.w308309 hg _ _ q).trans hn.le⟩

theorem w684994 {z : M.F} {R : ℕ} (hz : z.v804745 R) :
    𝔟.v748064 g z = ∫ a in (R - 1 : ℝ)..R, (𝔟.w582301 g (2 * R) z a - R * 𝔟.v857391) :=
  tendsto_nhds_unique (𝔟.w318974 hg z) (𝔟.w253814 hg hz)

theorem w090779 (z z' : M.F) : |𝔟.v748064 g z - 𝔟.v748064 g z'| ≤ √𝔟.v857391 * dist z z' :=
  le_of_tendsto' ((𝔟.w318974 hg z).sub (𝔟.w318974 hg z')).abs (𝔟.w308309 hg z z')

end w657597
end w904492
end w357961
