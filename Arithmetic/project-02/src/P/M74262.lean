module

public import P.M75561
import P.M11857
import P.M47583
import P.M74142

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w904492
variable {K : Type} [Field K] {M : w322504.{0} K}

section w645948
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 w359321 : w657597 M) (c c' : w569116 M)
include hg
variable [Infinite K]
omit hg in
theorem w569116.w915945 :
    Tendsto (fun s : OnePoint K => w530770 (c.v892529 (v749107 s)) (c'.v892529 (v749107 s))) cofinite (𝓝 (c.w545985 c')) :=
  c.w734004 c' ▸ c.w347383 c'
omit hg in
theorem w569116.w467396 {p : K × K} (hp : p ≠ 0) : c.w545985 c' ≤ w530770 (c.v892529 p) (c'.v892529 p) := by
  rw [c.w734004, ← one_mul (c.w772724 c')]
  exact (w947366 hp).w732410 (fun _ => rfl) fun _ => rfl
omit hg in
theorem w569116.w439138 {p : K × K} (hp : p ≠ 0) : c.w545985 c = w225675 (c.v892529 p) ^ 2 := by
  rw [c.w734004, ← one_mul (c.w772724 c)]
  exact (w947366 hp).w293801 fun _ => rfl
theorem w569116.w215048 (q : ℕ) : q * c.w545985 c' ≤ w530770 (c.w324956 g hg q) (c'.w324956 g hg q) :=
  c.w734004 c' ▸ (w232871 hg q).w732410 (fun _ => rfl) fun _ => rfl
theorem w569116.w303705 (q : ℕ) : w225675 (c.w324956 g hg q) ^ 2 = q * c.w545985 c :=
  c.w734004 c ▸ ((w232871 hg q).w293801 fun _ => rfl).symm
private theorem w569116.w431650 (q : ℕ) : w225675 (c.w324956 g hg q) = √q * √(c.w545985 c) := by
  rw [← Real.sqrt_mul q.cast_nonneg, ← c.w303705 hg, Real.sqrt_sq (w603083 _)]
private theorem w569116.w314603 (q : ℕ) : dist (c.w324956 g hg q) (c'.w324956 g hg q) ≤ √q * c.w619297 c' := by
  rw [w569116.w619297, ← Real.sqrt_mul q.cast_nonneg]
  refine Real.le_sqrt_of_sq_le ?_
  rw [v758105, c.w303705 hg, c'.w303705 hg]
  linarith [w569116.w215048 hg c c' q]
omit hg in
theorem w569116.w439061 (z : M.F) :
    ∃ r, Tendsto (fun s : OnePoint K => w530770 z (c.v892529 (v749107 s))) cofinite (𝓝 r) := c.w475410 z
theorem w569116.w935685 (z z' : M.F) {r : ℝ}
    (hr : Tendsto (fun s : OnePoint K => w530770 z' (c.v892529 (v749107 s))) cofinite (𝓝 r)) :
    c.v748064 g z + r ≤ c.v748064 g (z ⊞₂ z') := by
  refine le_sub_iff_add_le'.1 (w632416.w140063 (w632416.w559305 r) (c.w338947 hg z _) fun q => ?_)
  have := w828581 (c.w324956 g hg q) (w459726 z q) (w768039 fun _ => z')
  rw [w569116.w028214, w583586, w044525, w044525 (w459726 z q)]
  linarith [c.w047780 hg hr q]
set_option linter.unusedSectionVars false in
theorem w569116.w863831 (z : M.F) : c.v748064 g z ≤ w530770 z (c.v892529 (w110438 g)) := by
  have hp : w110438 g ≠ 0 := fun h => hg (by
    rw [w110438, Prod.mk_eq_zero, neg_eq_zero] at h
    rw [Matrix.det_fin_two, h.1, h.2, zero_mul, zero_mul, sub_zero])
  have const : ∀ S, (w657597.const S).v748064 g z = w530770 (w560912.v777704 ((w657597.const S).v892529 (w110438 g))) z := fun S => by
    rw [w657597.w058401 hg, w657597.w166962]
  have bot : w530770 (w560912.v777704 ((w657597.const ⊥).v892529 (w110438 g))) z = 0 := by rw [w657597.w166962, w560912.w390320, w468558]
  rw [c.w930092 (by rw [w657597.w058401 hg, w560912.w259590]), w044525,
    (w947366 hp).w046479 (c := c) (fun _ => rfl)]
  exact c.w488024 ((const _).trans bot) bot (const _) fun a => (c.step a).w863831 hg z
theorem w569116.w169465 (z z' : M.F) :
    (c.v748064 g z - c.v748064 g z') - (c'.v748064 g z - c'.v748064 g z') ≤ dist z z' * c.w619297 c' := by
  refine w632416.w140063 (u := fun q => c.w028214 hg z' z q - c'.w028214 hg z' z q) ?_ (w632416.w559305 _) fun q => ?_
  · simpa only [sub_div] using (c.w338947 hg z' z).sub (c'.w338947 hg z' z)
  have := (w097848 (w459726 z q) (w459726 z' q) _ _).trans
    (mul_le_mul_of_nonneg_left (w569116.w314603 hg c c' q) dist_nonneg)
  rw [w738349, w632416.w981171] at this
  rw [w569116.w028214, w569116.w028214]
  linarith
theorem w569116.w887848 (z z' : M.F) : c.v748064 g z - c.v748064 g z' ≤ dist z z' * √(c.w545985 c) := by
  refine w632416.w140063 (c.w338947 hg z' z) (w632416.w559305 _) fun q => ?_
  rw [w569116.w028214, w044525, w044525 (w459726 z' q), ← w632416.w981171, ← w738349, ← c.w431650 hg, mul_comm]
  exact w000746 _ _ _
set_option linter.unusedSectionVars false in
theorem w569116.w508263 : w496661 (c.v748064 g) := fun z z' t ht => by
  refine le_of_tendsto_of_tendsto' (((c.w596960 hg z).const_mul _).add ((c.w596960 hg z').const_mul _))
    (c.w596960 hg _) fun q => ?_
  have := w135531 (c.w324956 g hg q) (w459726 z q) (w459726 z' q) t ht
  simp only [← mul_div_assoc, ← add_div, w596065 z z' q ht, w044525 _ (c.w324956 g hg q)]
  exact div_le_div_of_nonneg_right (by linarith) q.cast_nonneg
theorem w569116.w743235 (z z' : M.F) :
    c.w545985 c' - √(dist z z' ^ 2 + c.w545985 c - 2 * (c.v748064 g z' - c.v748064 g z)) * √(c'.w545985 c') ≤
      c'.v748064 g z' - c'.v748064 g z := by
  refine le_of_tendsto_of_tendsto (((((c.w338947 hg z z').const_mul 2).const_sub _).sqrt.mul_const _).const_sub _)
    (c'.w338947 hg z z') ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  have pos : (0 : ℝ) < q := by exact_mod_cast hq
  have w617739 := w632416.w991076 (w459726 z q) (w459726 z' q) (c.w324956 g hg q) (c'.w324956 g hg q)
  have root : dist (w459726 z q) (w459726 z' q) ^ 2 + w225675 (c.w324956 g hg q) ^ 2 - 2 * c.w028214 hg z z' q =
      q * (dist z z' ^ 2 + c.w545985 c - 2 * (c.w028214 hg z z' q / q)) := by
    rw [w070130, c.w303705 hg]
    field_simp
  rw [← w569116.w028214, ← w569116.w028214, root, Real.sqrt_mul pos.le, c'.w431650 hg, w632416.w981171] at w617739
  rw [le_div_iff₀' pos]
  linarith [w569116.w215048 hg c c' q]
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
theorem w657597.w253446 (h : 𝔟.w015542) (h' : w359321.w015542) (z : M.F) :
    𝔟.v748064 g z - w359321.v748064 g z ≤ w225675 z * √(𝔟.v857391 + w359321.v857391 - 2 * (𝔟.v467638 w359321).v857391) := by
  refine w632416.w140063 (u := fun q => 𝔟.w446744 g z q - w359321.w446744 g z q) ?_ (w632416.w559305 _) fun q => ?_
  · simpa only [sub_div] using (𝔟.w318974 hg z).sub (w359321.w318974 hg z)
  have w305471 : dist (w560912.v777704 (𝔟.w324956 g q)) (w560912.v777704 (w359321.w324956 g q)) ≤ √q * √(𝔟.v857391 + w359321.v857391 - 2 * (𝔟.v467638 w359321).v857391) := by
    rw [← Real.sqrt_mul q.cast_nonneg]
    refine Real.le_sqrt_of_sq_le ?_
    rw [v758105, w560912.w626534, w560912.w626534, w560912.w229852, (w232871 hg q).val_eq,
      (w232871 hg q).val_eq]
    linarith [(w232871 hg q).w856078 𝔟 w359321]
  have := (w097848 (w459726 z q) (w459726 0 q) _ _).trans (mul_le_mul_of_nonneg_left w305471 dist_nonneg)
  rw [w738349, w632416.w981171] at this
  rw [w657597.w446744, w657597.w446744, w225675]
  linarith
theorem w072233 (c : w569116 M) (z : M.F) (R : ℕ) (hz : w327685 z R) :
    limUnder cofinite (fun s : K => w530770 z (c.v892529 (s, 1))) ≤ c.w625229 g z R ∧
      c.w625229 g z R ≤ w530770 z (c.v892529 (-g 0 1, g 0 0)) := by
  obtain ⟨r, hr⟩ := c.w439061 z
  have zero : c.v748064 g 0 = 0 := by simp [w569116.v748064, w657597.w179061 hg, w560912.w745794]
  rw [← c.w588048 hg hz, (w708634 (F := fun p => w530770 z (c.v892529 p)) hr).limUnder_eq]
  exact ⟨by simpa only [zero, zero_add, w305512] using c.w935685 hg 0 z hr, c.w863831 hg z⟩
end w645948
end w904492
end w357961
