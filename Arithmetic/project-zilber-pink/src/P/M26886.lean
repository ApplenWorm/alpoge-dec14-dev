module

public import P.M47387
public import P.M58294

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace w357961
namespace w560912
open w903466 w919496
variable {L : Type*} [w694147 L]

theorem w698036 (x y : w560912 L) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    val (x.step a) ≤ val (y.step (a - r)) + dist x y ^ 2 / r ^ 2 := by
  have h := (le_div_iff₀' (by positivity)).2 (w178012 x y a hr)
  have := w472769 (inf_le_right : x.step a ⊓ y.step (a - r) ≤ _)
  unfold rel at h
  linarith

private theorem w198606 {α X : Type*} [PseudoMetricSpace X] {l : Filter α}
    {x : α → X} {x₀ : X} (hx : Tendsto x l (𝓝 x₀)) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, dist (x n) x₀ ^ 2 / r ^ 2 < ε :=
  (((tendsto_iff_dist_tendsto_zero.1 hx).pow 2).div_const _).eventually_lt_const (by simpa)

theorem w281593 {L' : Type*} [w694147 L'] {α : Type*} {l : Filter α} [l.NeBot]
    {x : α → w560912 L}
    {y : α → w560912 L'} {x₀ : w560912 L} {y₀ : w560912 L'} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, val ((x n).step a) ≤ val ((y n).step a)) (a : ℝ) :
    val (x₀.step a) ≤ val (y₀.step a) := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨b, hb, hbv⟩ := w936206 y₀ a (ε := ε / 3) (by positivity)
  obtain ⟨r, hr, rfl⟩ : ∃ r > 0, b = a - r - r := ⟨(a - b) / 2, by linarith, by ring⟩
  obtain ⟨n, hn1, hn2⟩ := ((w198606 hx r (ε := ε / 3) (by positivity)).and
    (w198606 hy r (ε := ε / 3) (by positivity))).exists
  have e1 := w698036 x₀ (x n) a hr
  rw [dist_comm] at e1
  linarith [h n (a - r), w698036 (y n) y₀ (a - r) hr]

private local instance w408477 (x : w560912 L) : IsFiniteMeasure (w663959 x x) :=
  (w254733 x x).choose_spec.1

private local instance w509668 (x : w560912 L) : IsFiniteMeasure x.v008408 := by
  unfold v008408
  infer_instance

private theorem w732276 (x : w560912 L) (a : ℝ) : x.v008408.real (Set.Ici a) = val (x.step a) := by
  have h1 : (w663959 x x).real (Set.Ici a ×ˢ Set.Ici a) = val (x.step a ⊓ x.step a) :=
    (w254733 x x).choose_spec.2 a a
  rw [v008408, map_measureReal_apply measurable_fst measurableSet_Ici, ← Set.prod_univ,
    ← Set.Ici_union_Iio (a := a), Set.prod_union, measureReal_union
      (Set.disjoint_prod.2 (.inr (Set.Ici_disjoint_Iio le_rfl))) (measurableSet_Ici.prod
      measurableSet_Iio), h1, w399117, rel, add_sub_cancel]

theorem w587381 {L' : Type*} [w694147 L'] {α : Type*} {l : Filter α} [l.NeBot]
    {x : α → w560912 L}
    {y : α → w560912 L'} {x₀ : w560912 L} {y₀ : w560912 L'} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, val ((x n).step a) = val ((y n).step a)) : x₀.v008408 = y₀.v008408 := by
  refine Measure.ext_of_Ici _ _ fun a => ?_
  rw [← ofReal_measureReal, ← ofReal_measureReal, w732276, w732276,
    le_antisymm (w281593 hx hy (fun n b => (h n b).le) a)
      (w281593 hy hx (fun n b => (h n b).ge) a)]

theorem w798857 (t : ℝ≥0) {x y : w560912 L} (h : x ≤ y) : t • x ≤ t • y := by
  intro a
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · simpa only [w927538 ht] using h _

theorem w908556 (A : ℝ≥0) {x y : w560912 L} (h : x ≤ y) : x.v311397 A ≤ y.v311397 A := by
  intro a
  rw [w664324, w664324]
  split_ifs <;> simp [h a]

theorem w139378 {t : ℝ≥0} (ht : t ≠ 0) (x : w560912 L) (c : ℝ) :
    t • x.v933416 c = (t • x).v933416 (t * c) := by
  refine w560912.ext (funext fun a => ?_)
  simp [w927538 ht, sub_div, ht]

private theorem w483824 (x : w560912 L) (c d : ℝ) :
    dist (x.v933416 c) (x.v933416 d) ≤ |c - d| * √(v296260 L) := by
  apply w363269 (abs_nonneg _) <;> intro a <;> simp only [w328518] <;>
    exact x.anti (by linarith [le_abs_self (c - d), neg_abs_le (c - d)])

theorem w701346 {α : Type*} {l : Filter α} {x : α → w560912 L} {c : α → ℝ} {x₀ : w560912 L}
    {c₀ : ℝ}
    (hx : Tendsto x l (𝓝 x₀)) (hc : Tendsto c l (𝓝 c₀)) :
    Tendsto (fun n => (x n).v933416 (c n)) l (𝓝 (x₀.v933416 c₀)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hx ⊢
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_triangle _ (x₀.v933416 (c n)) _).trans
    (add_le_add (w600814 (x n) x₀ (c n)).le (w483824 x₀ (c n) c₀))) ?_
  simpa [Real.dist_eq] using hx.add ((tendsto_iff_dist_tendsto_zero.1 hc).mul_const (√(v296260 L)))

end w560912
end w357961
