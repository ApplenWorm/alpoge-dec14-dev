import Mathlib

open MeasureTheory Metric Set MvPolynomial Filter Topology
open scoped ContDiff

namespace w439130.w772194.w187975.w317737

variable {d : ℕ}

private def v412643 (i : Fin d) : C(EuclideanSpace ℝ (Fin d), ℝ) :=
  ⟨fun x => x i, by fun_prop⟩

private theorem w478229 (P : MvPolynomial (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    aeval v412643 P x = eval (fun i => x i) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, v412643]

private theorem w872589 :
    (aeval (R := ℝ) (v412643 (d := d))).range.SeparatesPoints := by
  intro x y hxy
  have : ∃ i, x i ≠ y i := by
    by_contra h
    push Not at h
    exact hxy (by ext i; exact h i)
  obtain ⟨i, hi⟩ := this
  exact ⟨_, ⟨v412643 i, ⟨X i, by simp⟩, rfl⟩, by simpa [v412643] using hi⟩

private theorem w509490 (f : C(EuclideanSpace ℝ (Fin d), ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : MvPolynomial (Fin d) ℝ, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
      |eval (fun i => x i) P - f x| < ε := by
  obtain ⟨g, ⟨P, rfl⟩, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
    w872589 f (isCompact_closedBall 0 1) hε
  exact ⟨P, fun x hx => by simpa [w478229, Real.norm_eq_abs] using hg x hx⟩

private noncomputable def w670971 (w : EuclideanSpace ℝ (Fin d) → ℝ) (k : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⨆ y : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, (w y - k * dist x y)

section Bounded

variable {w : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ} (hM : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, w y ≤ M)
  {k : ℝ} (hk : 0 ≤ k)
include hM hk

private theorem v992363 (x : EuclideanSpace ℝ (Fin d)) :
    BddAbove (range fun y : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 => w y - k * dist x y) := by
  refine ⟨M, ?_⟩
  rintro _ ⟨y, rfl⟩
  have := hM y y.2
  nlinarith [dist_nonneg (x := x) (y := (y : EuclideanSpace ℝ (Fin d)))]

private theorem w839377 {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedBall 0 1) :
    w x ≤ w670971 w k x := by
  have := le_ciSup (v992363 hM hk x) ⟨x, hx⟩
  simpa [w670971] using this

private theorem w428911 (x : EuclideanSpace ℝ (Fin d)) : w670971 w k x ≤ M :=
  ciSup_le fun y => by
    have := hM y y.2
    nlinarith [dist_nonneg (x := x) (y := (y : EuclideanSpace ℝ (Fin d)))]

private theorem w786700 :
    LipschitzWith k.toNNReal (w670971 w k) := by
  refine LipschitzWith.of_le_add_mul' k fun x x' => ?_
  unfold w670971
  refine ciSup_le fun y => ?_
  have h1 := le_ciSup (v992363 hM hk x') y
  have h2 := mul_le_mul_of_nonneg_left (dist_triangle x' x (y : EuclideanSpace ℝ (Fin d))) hk
  rw [dist_comm x' x] at h2
  linarith

end Bounded

theorem w192235 (w : EuclideanSpace ℝ (Fin d) → ℝ) {b c : ℝ}
    (hw : UpperSemicontinuousOn w (closedBall 0 1)) (hb : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, b ≤ w y)
    (hP : ∀ P : MvPolynomial (Fin d) ℝ, (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, w y ≤ eval (fun i => y i) P) →
      c ≤ ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) 1, eval (fun i => y i) P) :
    c ≤ ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) 1, w y := by
  obtain ⟨M, hM⟩ := hw.bddAbove_of_isCompact (isCompact_closedBall 0 1)
  have hM' : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, w y ≤ M := fun y hy => hM ⟨y, hy, rfl⟩
  have hpos : ∀ k : ℕ, (0 : ℝ) < 1 / (k + 1) := fun k => by positivity
  have hP' : ∀ k : ℕ, ∃ P : MvPolynomial (Fin d) ℝ, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
      |eval (fun i => x i) P - (w670971 w k x + 1 / (k + 1))| < 1 / (k + 1) := fun k =>
    w509490 ⟨fun x => w670971 w k x + 1 / (k + 1),
      ((w786700 hM' k.cast_nonneg).continuous.add continuous_const)⟩ (hpos k)
  choose P w248363 using hP'
  have w448920 : ∀ k, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, w x ≤ eval (fun i => x i) (P k) := by
    intro k x hx
    have h1 := w839377 hM' k.cast_nonneg hx
    have h2 := (abs_lt.1 (w248363 k x hx)).1
    linarith
  have hbelow : ∀ k, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
      eval (fun i => x i) (P k) ≤ w670971 w k x + 2 / (k + 1) := by
    intro k x hx
    have h2 := (abs_lt.1 (w248363 k x hx)).2
    have : (2 : ℝ) / (k + 1) = 1 / (k + 1) + 1 / (k + 1) := by ring
    linarith
  have hlim : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
      Tendsto (fun k => eval (fun i => x i) (P k)) atTop (𝓝 (w x)) := by
    intro x hx
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun k => lt_of_lt_of_le ha (w448920 k x hx),
      fun a ha => ?_⟩
    set ε := (a - w x) / 2 with hε
    have hε0 : 0 < ε := by rw [hε]; linarith
    obtain ⟨δ, hδ, w252856⟩ := Metric.mem_nhdsWithin_iff.1 (hw x hx (w x + ε) (by linarith))
    obtain ⟨N, hN⟩ := exists_nat_gt (max ((M - w x) / δ) (2 / ε))
    filter_upwards [eventually_ge_atTop N] with k hk
    have w844260 : (N : ℝ) ≤ k := by exact_mod_cast hk
    have w578897 : (M - w x) / δ < k := lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hN) w844260
    have w053627 : 2 / ε < k := lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hN) w844260
    have hsup : w670971 w k x ≤ w x + ε := by
      refine ciSup_le fun y => ?_
      by_cases hy : dist (y : EuclideanSpace ℝ (Fin d)) x < δ
      · have : w y < w x + ε := w252856 ⟨mem_ball.2 hy, y.2⟩
        have : 0 ≤ (k : ℝ) * dist x y := by positivity
        linarith
      · push Not at hy
        have w967500 := hM' y y.2
        have h3 : M - w x < k * δ := by rwa [div_lt_iff₀ hδ] at w578897
        rw [dist_comm] at hy
        have : (k : ℝ) * δ ≤ k * dist x y := mul_le_mul_of_nonneg_left hy k.cast_nonneg
        linarith
    have h2 : 2 / ((k : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε0] at w053627
      linarith
    have := hbelow k x hx
    linarith
  set C := |b| + |M| + 2 with hC
  have hbound : ∀ k, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, |eval (fun i => x i) (P k)| ≤ C := by
    intro k x hx
    have h1 := w448920 k x hx
    have h2 := hbelow k x hx
    have h3 := w428911 hM' (k := (k : ℝ)) k.cast_nonneg x
    have h4 := hb x hx
    have h5 : 2 / ((k : ℝ) + 1) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    rw [abs_le]; constructor <;> [nlinarith [neg_abs_le b, le_abs_self M, abs_nonneg M];
      nlinarith [le_abs_self M, abs_nonneg b]]
  have hcont : ∀ k, Continuous fun x : EuclideanSpace ℝ (Fin d) => eval (fun i => x i) (P k) := by
    intro k
    have : (fun x : EuclideanSpace ℝ (Fin d) => eval (fun i => x i) (P k)) = fun x => aeval v412643 (P k) x := by
      ext x; rw [w478229]
    rw [this]; exact (aeval v412643 (P k)).continuous
  have : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) :=
    ⟨by simpa using measure_ball_lt_top⟩
  have hae : ∀ᵐ x ∂(volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) 1)),
      Tendsto (fun k => eval (fun i => x i) (P k)) atTop (𝓝 (w x)) :=
    ae_restrict_of_forall_mem measurableSet_ball fun x hx => hlim x (ball_subset_closedBall hx)
  have hconv := tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun k => (hcont k).aestronglyMeasurable) (integrable_const C)
    (fun k => ae_restrict_of_forall_mem measurableSet_ball fun x hx => by
      simpa [Real.norm_eq_abs] using hbound k x (ball_subset_closedBall hx)) hae
  exact ge_of_tendsto' hconv fun k => hP (P k) (w448920 k)

end w439130.w772194.w187975.w317737
