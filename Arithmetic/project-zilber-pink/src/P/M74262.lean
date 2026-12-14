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
private theorem w056115 (p : K × K) (a : ℝ) : (c.v892529 p).step a = (c.step a).v892529 p := w023178.w120855 _ a
private theorem w863159 (q : ℕ) (a : ℝ) : (c.w324956 g hg q).step a = (c.step a).w324956 g q := w023178.w120855 _ a
private theorem w130402 (z z' : M.F) (q : ℕ) : dist (w459726 z q) (w459726 z' q) = √q * dist z z' := by
  rw [← Real.sqrt_sq dist_nonneg, w070130, Real.sqrt_mul q.cast_nonneg, Real.sqrt_sq dist_nonneg]
variable [Infinite K]
theorem w569116.w915945 :
    Tendsto (fun s : OnePoint K => w530770 (c.v892529 (v749107 s)) (c'.v892529 (v749107 s))) cofinite (𝓝 (c.w545985 c')) :=
  c.w734004 c' ▸ c.w347383 c'
theorem w569116.w467396 {p : K × K} (hp : p ≠ 0) : c.w545985 c' ≤ w530770 (c.v892529 p) (c'.v892529 p) := by
  simpa [← c.w734004] using (w947366 (M := M) hp).w732410 (w056115 c p) (w056115 c' p)
theorem w569116.w439138 {p : K × K} (hp : p ≠ 0) : c.w545985 c = w225675 (c.v892529 p) ^ 2 := by
  simpa [← c.w734004] using (w947366 (M := M) hp).w293801 (w056115 c p)
theorem w569116.w439061 (z : M.F) :
    ∃ r, Tendsto (fun s : OnePoint K => w530770 z (c.v892529 (v749107 s))) cofinite (𝓝 r) := c.w475410 z
include hg
theorem w569116.w215048 (q : ℕ) : q * c.w545985 c' ≤ w530770 (c.w324956 g hg q) (c'.w324956 g hg q) :=
  c.w734004 c' ▸ (w232871 hg q).w732410 (w863159 hg c q) (w863159 hg c' q)
theorem w569116.w303705 (q : ℕ) : w225675 (c.w324956 g hg q) ^ 2 = q * c.w545985 c :=
  c.w734004 c ▸ ((w232871 hg q).w293801 (w863159 hg c q)).symm
private theorem w569116.w431650 (q : ℕ) : w225675 (c.w324956 g hg q) = √q * √(c.w545985 c) := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg q), ← c.w303705 hg q, Real.sqrt_sq (w603083 _)]
private theorem w569116.w314603 (q : ℕ) : dist (c.w324956 g hg q) (c'.w324956 g hg q) ≤ √q * c.w619297 c' := by
  rw [w569116.w619297, ← Real.sqrt_mul q.cast_nonneg]
  refine Real.le_sqrt_of_sq_le ?_
  rw [v758105, c.w303705 hg, c'.w303705 hg]
  nlinarith [c.w215048 hg c' q]
theorem w569116.w935685 (z z' : M.F) {r : ℝ}
    (hr : Tendsto (fun s : OnePoint K => w530770 z' (c.v892529 (v749107 s))) cofinite (𝓝 r)) :
    c.v748064 g z + r ≤ c.v748064 g (z ⊞₂ z') := by
  refine w632416.w140063 (((c.w596960 hg z).add (w632416.w559305 r)).congr
    fun q => (add_div _ _ _).symm) (c.w596960 hg (z ⊞₂ z')) fun q => ?_
  simp only [w583586, w044525 _ (c.w324956 g hg q)]
  linarith [c.w047780 hg hr q, w828581 (c.w324956 g hg q) (w459726 z q) (w768039 fun _ => z')]
set_option linter.unusedSectionVars false in
theorem w569116.w863831 (z : M.F) : c.v748064 g z ≤ w530770 z (c.v892529 (w110438 g)) := by
  have R := w947366 (M := M) (p := w110438 g) fun h => hg <| by
    simp_all [w110438, Prod.ext_iff, Matrix.det_fin_two]
  rw [c.w930092 (z := z) (by rw [w657597.w058401 hg, w560912.w259590]), w044525, R.w046479 (w056115 c _)]
  refine c.w488024 ?_ ?_ ?_ fun a => w657597.w863831 _ hg z <;>
    simp [w657597.w058401 hg, w560912.w390320, w530770, w225675, dist_comm,
      R.v906890, R.top]
theorem w569116.w169465 (z z' : M.F) :
    (c.v748064 g z - c.v748064 g z') - (c'.v748064 g z - c'.v748064 g z') ≤ dist z z' * c.w619297 c' := by
  refine w632416.w140063 (((c.w338947 hg z' z).sub (c'.w338947 hg z' z)).congr
    fun q => (sub_div _ _ _).symm) (w632416.w559305 _) fun q => ?_
  have hq := w097848 (w459726 z q) (w459726 z' q) (c.w324956 g hg q) (c'.w324956 g hg q)
  rw [w130402] at hq
  have := mul_le_mul_of_nonneg_left (c.w314603 hg c' q) (by positivity : 0 ≤ √q * dist z z')
  simp only [w569116.w028214]
  linarith [w632416.w981171 q (dist z z') (c.w619297 c')]
theorem w569116.w887848 (z z' : M.F) : c.v748064 g z - c.v748064 g z' ≤ dist z z' * √(c.w545985 c) := by
  refine w632416.w140063 (c.w338947 hg z' z) (w632416.w559305 _) fun q => ?_
  have h := w000746 (c.w324956 g hg q) (w459726 z q) (w459726 z' q)
  rw [c.w431650 hg, w130402] at h
  simp only [w569116.w028214, w044525 _ (c.w324956 g hg q)]
  linarith [w632416.w981171 q (dist z z') √(c.w545985 c)]
set_option linter.unusedSectionVars false in
theorem w569116.w508263 : w496661 (c.v748064 g) := fun x y t ht => by
  refine w632416.w140063 (u := fun q => (1 - t) * c.w028214 hg 0 x q + t * c.w028214 hg 0 y q)
    ((((c.w596960 hg x).const_mul (1 - t)).add ((c.w596960 hg y).const_mul t)).congr fun q => by
      unfold w569116.w028214; ring)
    (c.w596960 hg (w281695 x y t)) fun q => ?_
  have h := w135531 (c.w324956 g hg q) (w459726 x q) (w459726 y q) t ht
  rw [← w596065 x y q ht] at h
  simp only [w569116.w028214, w044525 _ (c.w324956 g hg q)]
  linarith
theorem w569116.w743235 (z z' : M.F) :
    c.w545985 c' - √(dist z z' ^ 2 + c.w545985 c - 2 * (c.v748064 g z' - c.v748064 g z)) * √(c'.w545985 c') ≤
      c'.v748064 g z' - c'.v748064 g z := by
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds.sub (((tendsto_const_nhds.sub
      ((c.w338947 hg z z').const_mul 2)).sqrt).mul_const _)) (c'.w338947 hg z z') ?_
  filter_upwards [eventually_ge_atTop 1] with q hq
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have key := w632416.w991076 (w459726 z q) (w459726 z' q) (c.w324956 g hg q) (c'.w324956 g hg q)
  have e : dist (w459726 z q) (w459726 z' q) ^ 2 + w225675 (c.w324956 g hg q) ^ 2 -
      2 * (w530770 (w459726 z' q) (c.w324956 g hg q) - w530770 (w459726 z q) (c.w324956 g hg q)) =
      q * (dist z z' ^ 2 + c.w545985 c - 2 * (c.w028214 hg z z' q / q)) := by
    rw [w070130, c.w303705 hg, w569116.w028214]; field_simp
  rw [e, Real.sqrt_mul hq'.le, c'.w431650 hg, w632416.w981171] at key
  rw [le_div_iff₀ hq']
  simp only [w569116.w028214] at key ⊢
  nlinarith [c.w215048 hg c' q]
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
theorem w657597.w253446 (h : 𝔟.w015542) (h' : w359321.w015542) (z : M.F) :
    𝔟.v748064 g z - w359321.v748064 g z ≤ w225675 z * √(𝔟.v857391 + w359321.v857391 - 2 * (𝔟.v467638 w359321).v857391) := by
  refine w632416.w140063 (((𝔟.w596960 hg z).sub (w359321.w596960 hg z)).congr
    fun q => (sub_div _ _ _).symm) (w632416.w559305 _) fun q => ?_
  have R := w232871 (M := M) hg q
  have w513829 : dist (w560912.v777704 (𝔟.w324956 g q)) (w560912.v777704 (w359321.w324956 g q)) ≤
      √q * √(𝔟.v857391 + w359321.v857391 - 2 * (𝔟.v467638 w359321).v857391) := by
    rw [← Real.sqrt_mul q.cast_nonneg]
    refine Real.le_sqrt_of_sq_le ?_
    rw [v758105, w560912.w626534, w560912.w626534, w560912.w229852]
    nlinarith [R.val_eq 𝔟, R.val_eq w359321, R.w856078 𝔟 w359321]
  have hq := w097848 (w459726 z q) (w459726 0 q) (w560912.v777704 (𝔟.w324956 g q)) (w560912.v777704 (w359321.w324956 g q))
  rw [show dist (w459726 z q) (w459726 (0 : M.F) q) = √q * w225675 z from w130402 z 0 q] at hq
  have := mul_le_mul_of_nonneg_left w513829 (mul_nonneg (Real.sqrt_nonneg (q : ℝ)) (w603083 z))
  linarith [w632416.w981171 q (w225675 z) √(𝔟.v857391 + w359321.v857391 - 2 * (𝔟.v467638 w359321).v857391)]
theorem w072233 (c : w569116 M) (z : M.F) (R : ℕ) (hz : w327685 z R) :
    limUnder cofinite (fun s : K => w530770 z (c.v892529 (s, 1))) ≤ c.w625229 g z R ∧
      c.w625229 g z R ≤ w530770 z (c.v892529 (-g 0 1, g 0 0)) := by
  rw [← c.w588048 hg hz]
  obtain ⟨r, hr⟩ := c.w439061 z
  have h0 : c.v748064 g 0 = 0 := tendsto_nhds_unique (c.w596960 hg 0) (by simp)
  refine ⟨((w708634 (F := fun p => w530770 z (c.v892529 p)) hr).limUnder_eq).trans_le ?_, c.w863831 hg z⟩
  have := c.w935685 hg 0 z hr
  rwa [h0, zero_add, w661912, w560912.v974325, w560912.w618397, w560912.w352774] at this
end w645948
end w904492
end w357961
