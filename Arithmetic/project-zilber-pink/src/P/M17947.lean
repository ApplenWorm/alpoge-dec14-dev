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
  have e : f' = fun a => (Set.Iic R).indicator f a + (Set.Ioi (R - 1)).indicator f (a - 1) := by
    funext a
    rcases le_or_gt a R with h | h
    · simp [h, h.not_gt, low a h]
    · simp [h, h.not_ge, high a h]
  rw [e, integral_add (hf.indicator measurableSet_Iic) ((hf.indicator measurableSet_Ioi).comp_sub_right 1),
    integral_sub_right_eq_self (fun a => (Set.Ioi (R - 1)).indicator f a), integral_indicator measurableSet_Iic,
    integral_indicator measurableSet_Ioi, ← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn,
    ← intervalIntegral.integral_Iic_add_Ioi (b := R - 1) hf.integrableOn hf.integrableOn]
  ring

private theorem w485164 {c : ℕ → ℝ} {N : ℕ} {m : ℝ} (h : ∀ q ≥ N, c (q + 1) = c q + m) :
    Tendsto (fun q : ℕ => c q / q) atTop (𝓝 m) := by
  have lin : ∀ q ≥ N, c q = c N + (q - N) * m := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => simp
    | succ q hq ih => rw [h q hq, ih]; push_cast; ring
  have lim := (tendsto_const_div_atTop_nhds_zero_nat (c N - N * m)).const_add m
  refine (add_zero m ▸ lim).congr' ((eventually_gt_atTop N).mono fun q hq => ?_)
  have : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  dsimp only
  rw [lin q hq.le]
  field_simp
  ring

private theorem w807269 {c : ℕ → ℝ}
    (h : ∀ ε > 0, ∃ (c' : ℕ → ℝ) (m : ℝ), Tendsto c' atTop (𝓝 m) ∧ ∀ q, |c q - c' q| ≤ ε) :
    ∃ m, Tendsto c atTop (𝓝 m) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨c', m, hm, hc⟩ := h (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hm.cauchySeq (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := abs_le.1 (hc n)
  have h2 := abs_le.1 (hc N)
  have h3 := abs_lt.1 (Real.dist_eq _ _ ▸ hN n hn)
  rw [Real.dist_eq]
  exact abs_lt.2 ⟨by linarith, by linarith⟩

section
variable {J : Type} [Fintype J]
theorem w758528 (x y : J → M.F) : dist (w768039 x) (w768039 y) ^ 2 = ∑ j, dist (x j) (y j) ^ 2 := by
  simp only [v758105, ← w206583, w075336]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

theorem w103794 (S : J → M.Sub Unit) : w560912.v777704 (w264436 S) = w768039 fun j => w560912.v777704 (S j) := by
  ext1; funext a
  show _ = w264436 fun j => (w560912.v777704 (S j)).step a
  by_cases h0 : a ≤ 0 <;> by_cases h1 : a ≤ 1 <;> simp [w560912.w340612, h0, h1, w800802, w738055]
end

theorem w894653 (z : M.F) (q : ℕ) (a : ℝ) : (w459726 z q).step a = w264436 fun i : Fin q => z.step (a - (i : ℕ)) := by
  simp only [w459726, ← w560912.w328518]
  rfl

theorem w738349 (z z' : M.F) (q : ℕ) : dist (w459726 z q) (w459726 z' q) = √q * dist z z' := by
  rw [← Real.sqrt_sq dist_nonneg, w459726, w459726, w758528]
  simp only [w560912.w600814, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.sqrt_mul q.cast_nonneg, Real.sqrt_sq dist_nonneg]

theorem w093234 {z : M.F} {R : ℕ} (h : w327685 z R) : z.v804745 R := by
  refine ⟨fun a ha => eq_top_iff.2 (h.2.1 ▸ z.anti ha), fun a ha => ?_⟩
  have c : (R : ℝ) + 1 ≤ ⌈a⌉ := by
    exact_mod_cast (Int.add_one_le_iff.2 (Int.lt_ceil.2 (by exact_mod_cast ha)) : (R : ℤ) + 1 ≤ ⌈a⌉)
  rw [h.1 a]
  exact eq_bot_iff.2 (h.2.2 ▸ z.anti c)

namespace w657597
variable (𝔟 : w657597 M) {g : Matrix (Fin 2) (Fin 2) K}

def w446744 (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (q : ℕ) : ℝ :=
  w530770 (w459726 z q) (w560912.v777704 (𝔟.w324956 g q)) - w530770 (w459726 (0 : M.F) q) (w560912.v777704 (𝔟.w324956 g q))

def w582301 (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (z : M.F) (a : ℝ) : ℝ := 𝔟.w545655 g q fun i => z.step (a - i)

private theorem w108305 (q : ℕ) (z : M.F) (a : ℝ) :
    w919496.val (𝔟.w324956 g q ⊓ (w459726 z q).step a) = 𝔟.w582301 g q z a := by
  rw [w894653]
  rfl

theorem w974207 (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (z z' : M.F) :
    Integrable fun a => 𝔟.w582301 g q z a - 𝔟.w582301 g q z' a := by
  refine ((w560912.w164374 (𝔟.w324956 g q) (w459726 z q)).sub
    (w560912.w164374 (𝔟.w324956 g q) (w459726 z' q))).congr (.of_forall fun a => ?_)
  simp only [Pi.sub_apply, w108305, sub_sub_sub_cancel_right]

theorem w962616 (g : Matrix (Fin 2) (Fin 2) K) (z z' : M.F) (q : ℕ) :
    𝔟.w446744 g z q - 𝔟.w446744 g z' q = ∫ a, (𝔟.w582301 g q z a - 𝔟.w582301 g q z' a) := by
  rw [w446744, w446744, sub_sub_sub_cancel_right, w044525, w044525 (w459726 z' q), w560912.w881173,
    w560912.w881173, ← integral_sub (w560912.w164374 _ _) (w560912.w164374 _ _)]
  simp only [w108305, sub_sub_sub_cancel_right]

theorem w314344 (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : 𝔟.w446744 g 0 q = 0 := sub_self _

theorem w628424 (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (q : ℕ) :
    𝔟.w446744 g z q = ∫ a, (𝔟.w582301 g q z a - 𝔟.w582301 g q 0 a) := by
  rw [← w962616, w314344, sub_zero]

variable (hg : g.det ≠ 0)
include hg

theorem w822140 {z : M.F} {R : ℝ} (hz : z.v804745 R) {q : ℕ} {a : ℝ} (h : a ≤ q - R) (n : ℕ) :
    𝔟.w582301 g (q + n) z a = 𝔟.w582301 g q z a + n * 𝔟.v857391 :=
  𝔟.w790136 hg (fun i hi => hz.low _ (by have : (q : ℝ) ≤ i := (by exact_mod_cast hi); linarith)) n

theorem w617606 {z : M.F} {R : ℝ} (hz : z.v804745 R) (q : ℕ) {a : ℝ} (h : R < a) :
    𝔟.w582301 g (q + 1) z a = 𝔟.w582301 g q z (a - 1) := by
  rw [w582301, 𝔟.w852811 hg (X := fun i : ℕ => z.step (a - i)) (by simpa using hz.high a h)]
  simp [w582301, sub_add_eq_sub_sub_swap]

theorem w218845 {R : ℕ} {a : ℝ} (h : a ∈ Set.Ioc (R - 1 : ℝ) R) : 𝔟.w582301 g (2 * R) 0 a = R * 𝔟.v857391 := by
  have top : ∀ i ≥ R, (0 : M.F).step (a - i) = ⊤ := fun i hi => by
    rw [w560912.w767154, ite_eq_left (by linarith [h.2, show (R : ℝ) ≤ i by exact_mod_cast hi])]
  have bot : ∀ i < R, (0 : M.F).step (a - i) = ⊥ := fun i hi => by
    rw [w560912.w767154, ite_eq_right (not_le.2 (by linarith [h.1, show (i : ℝ) + 1 ≤ R by exact_mod_cast hi]))]
  rw [w582301, two_mul, 𝔟.w731695 hg R (X := fun i : ℕ => (0 : M.F).step (a - i)) bot]
  simpa [𝔟.w719003] using 𝔟.w790136 hg (q := 0)
    (X := fun i : ℕ => (0 : M.F).step (a - ↑(i + R))) (fun i _ => top _ (by omega)) R

theorem w568290 {z : M.F} {R : ℕ} (hz : z.v804745 R) {q : ℕ} (hq : 2 * R ≤ q) : 𝔟.w446744 g z (q + 1) =
    𝔟.w446744 g z q + ∫ a in (R - 1 : ℝ)..R, (𝔟.w582301 g (2 * R) z a - R * 𝔟.v857391) := by
  have h0 : (0 : M.F).v804745 R := w560912.w072133.mono (Nat.cast_nonneg R)
  have hq' : (R : ℝ) ≤ q - R := by linarith [show (2 * R : ℝ) ≤ q by exact_mod_cast hq]
  rw [w628424, w628424]
  refine (w410461 (𝔟.w974207 g q z 0) R (fun a ha => ?_) (fun a ha => ?_)).trans
    (congrArg _ (intervalIntegral.integral_congr_ae (.of_forall fun a ha => ?_)))
  · rw [𝔟.w822140 hg hz (ha.trans hq') 1, 𝔟.w822140 hg h0 (ha.trans hq') 1]
    ring
  · rw [𝔟.w617606 hg hz q ha, 𝔟.w617606 hg h0 q ha]
  rw [Set.uIoc_of_le (by linarith)] at ha
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hq
  have le : a ≤ ((2 * R : ℕ) : ℝ) - R := by push_cast; linarith [ha.2]
  rw [𝔟.w822140 hg hz le, 𝔟.w822140 hg h0 le, 𝔟.w218845 hg ha]
  ring

theorem w308309 (z z' : M.F) (q : ℕ) :
    |𝔟.w446744 g z q / q - 𝔟.w446744 g z' q / q| ≤ √𝔟.v857391 * dist z z' := by
  rcases q.eq_zero_or_pos with rfl | hq
  · simp
    positivity
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hn : w225675 (w560912.v777704 (𝔟.w324956 g q)) = √q * √𝔟.v857391 := by
    rw [← Real.sqrt_mul hq'.le, ← 𝔟.w476950 (g := g) hg q, ← Real.sqrt_sq (w603083 (w560912.v777704 (𝔟.w324956 g q))),
      w560912.w626534]
    rfl
  rw [← sub_div, abs_div, abs_of_pos hq', div_le_iff₀ hq', w446744, w446744, sub_sub_sub_cancel_right,
    w044525 (w459726 z q), w044525 (w459726 z' q)]
  refine (w366186 _ _ _).trans (le_of_eq ?_)
  rw [hn, w738349]
  linear_combination (√𝔟.v857391 * dist z z') * Real.mul_self_sqrt hq'.le

theorem w253814 {z : M.F} {R : ℕ} (hz : z.v804745 R) : Tendsto (fun q : ℕ => 𝔟.w446744 g z q / q)
    atTop (𝓝 (∫ a in (R - 1 : ℝ)..R, (𝔟.w582301 g (2 * R) z a - R * 𝔟.v857391))) :=
  w485164 fun _ hq => 𝔟.w568290 hg hz hq

theorem w318974 (z : M.F) : Tendsto (fun q : ℕ => 𝔟.w446744 g z q / q) atTop (𝓝 (𝔟.v748064 g z)) := by
  refine tendsto_nhds_limUnder (w807269 fun ε hε => ?_)
  obtain ⟨n, hn⟩ := (((w560912.w805022 z).comp tendsto_natCast_atTop_atTop).eventually
    (Metric.ball_mem_nhds z (by positivity : 0 < ε / (√𝔟.v857391 + 1)))).exists
  refine ⟨_, _, 𝔟.w253814 hg (R := n) (by simpa using w560912.w750666 z n), fun q => ?_⟩
  refine (𝔟.w308309 hg z _ q).trans
    ((mul_le_mul_of_nonneg_left (Metric.mem_ball'.1 hn).le (Real.sqrt_nonneg _)).trans ?_)
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  linarith

theorem w684994 {z : M.F} {R : ℕ} (hz : z.v804745 R) :
    𝔟.v748064 g z = ∫ a in (R - 1 : ℝ)..R, (𝔟.w582301 g (2 * R) z a - R * 𝔟.v857391) :=
  tendsto_nhds_unique (𝔟.w318974 hg z) (𝔟.w253814 hg hz)

theorem w090779 (z z' : M.F) : |𝔟.v748064 g z - 𝔟.v748064 g z'| ≤ √𝔟.v857391 * dist z z' :=
  le_of_tendsto ((𝔟.w318974 hg z).sub (𝔟.w318974 hg z')).abs
    (.of_forall fun q => 𝔟.w308309 hg z z' q)

end w657597
end w904492
end w357961
