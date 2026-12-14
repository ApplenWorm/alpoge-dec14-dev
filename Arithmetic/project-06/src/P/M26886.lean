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
  have h : rel (x.step a) (y.step (a - r)) ≤ dist x y ^ 2 / r ^ 2 :=
    (le_div_iff₀' (by positivity)).2 (w178012 x y a hr)
  have := w472769 (inf_le_right : x.step a ⊓ y.step (a - r) ≤ _)
  rw [rel] at h
  linarith

theorem w281593 {L' : Type*} [w694147 L'] {α : Type*} {l : Filter α} [l.NeBot] {x : α → w560912 L}
    {y : α → w560912 L'} {x₀ : w560912 L} {y₀ : w560912 L'} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, val ((x n).step a) ≤ val ((y n).step a)) (a : ℝ) : val (x₀.step a) ≤ val (y₀.step a) := by
  refine ge_of_tendsto (w945007 y₀ a) (eventually_nhdsWithin_of_forall fun b (hb : b < a) => ?_)
  have hr : 0 < (a - b) / 2 := by linarith
  set r := (a - b) / 2 with hrd
  have lim : Tendsto (fun n => val (y₀.step b) + dist (y n) y₀ ^ 2 / r ^ 2 + dist x₀ (x n) ^ 2 / r ^ 2) l
      (𝓝 (val (y₀.step b) + dist y₀ y₀ ^ 2 / r ^ 2 + dist x₀ x₀ ^ 2 / r ^ 2)) :=
    ((((hy.dist tendsto_const_nhds).pow 2).div_const _).const_add _).add
      (((tendsto_const_nhds.dist hx).pow 2).div_const _)
  simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero] at lim
  refine ge_of_tendsto' lim fun n => ?_
  have h₁ := w698036 x₀ (x n) a hr
  have h₂ := w698036 (y n) y₀ (a - r) hr
  rw [show a - r - r = b by rw [hrd]; ring] at h₂
  linarith [h n (a - r)]

theorem w587381 {L' : Type*} [w694147 L'] {α : Type*} {l : Filter α} [l.NeBot] {x : α → w560912 L}
    {y : α → w560912 L'} {x₀ : w560912 L} {y₀ : w560912 L'} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, val ((x n).step a) = val ((y n).step a)) : x₀.v008408 = y₀.v008408 :=
  w556583 _ fun a => by
    rw [w212221]
    exact le_antisymm (w281593 hy hx (fun n b => (h n b).ge) a)
      (w281593 hx hy (fun n b => (h n b).le) a)

theorem w798857 (t : ℝ≥0) {x y : w560912 L} (h : x ≤ y) : t • x ≤ t • y := fun a => by
  rw [v050755, v050755, w994537, w994537]
  split_ifs
  exacts [le_rfl, h _]

theorem w908556 (A : ℝ≥0) {x y : w560912 L} (h : x ≤ y) : x.v311397 A ≤ y.v311397 A := fun a => by
  rw [w664324, w664324]
  split_ifs
  exacts [le_rfl, h _, le_rfl]

theorem w139378 {t : ℝ≥0} (ht : t ≠ 0) (x : w560912 L) (c : ℝ) :
    t • x.v933416 c = (t • x).v933416 (t * c) := by
  refine w560912.ext (funext fun a => ?_)
  rw [w927538 ht, w328518, w328518, w927538 ht, sub_div,
    mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 ht)]

theorem w701346 {α : Type*} {l : Filter α} {x : α → w560912 L} {c : α → ℝ} {x₀ : w560912 L} {c₀ : ℝ}
    (hx : Tendsto x l (𝓝 x₀)) (hc : Tendsto c l (𝓝 c₀)) :
    Tendsto (fun n => (x n).v933416 (c n)) l (𝓝 (x₀.v933416 c₀)) := by
  have bound : ∀ n, dist ((x n).v933416 (c n)) (x₀.v933416 c₀) ≤ dist (x n) x₀ + |c n - c₀| * √(v296260 L) :=
    fun n => (dist_triangle _ (x₀.v933416 (c n)) _).trans (add_le_add (w600814 _ _ _).le
      (w363269 (abs_nonneg _) (fun a => x₀.anti (by linarith [le_abs_self (c n - c₀)]))
        fun a => x₀.anti (by linarith [neg_abs_le (c n - c₀)])))
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) bound ?_)
  simpa using (tendsto_iff_dist_tendsto_zero.1 hx).add ((hc.sub_const c₀).abs.mul_const √(v296260 L))

end w560912
end w357961
