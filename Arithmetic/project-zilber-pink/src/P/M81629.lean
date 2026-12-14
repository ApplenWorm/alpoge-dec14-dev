module

public import P.M47387
public import P.M95519
public import P.M20347
public import P.M00188

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
namespace w560912
open w903466 w919496
variable {L L' : Type*} [w694147 L] [w694147 L']

theorem w757108 {f : L → L'} (hf : Monotone f)
    (w994276 : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) (a b : L) :
    rel (f a) (f b) ≤ rel a b := by
  have := w472769 (le_inf (hf (inf_le_left : a ⊓ b ≤ a)) (hf inf_le_right))
  unfold w919496.rel
  linarith [w994276 a (a ⊓ b) inf_le_left]

theorem w733645 {f : L → L'} (hf : Monotone f)
    (w994276 : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) {α : Type*} {l : Filter α}
    [l.NeBot] {x : α → w560912 L} {y : α → w560912 L'} {x₀ : w560912 L} {y₀ : w560912 L'}
    (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, f ((x n).step a) ≤ (y n).step a) (a : ℝ) : f (x₀.step a) ≤ y₀.step a := by
  rw [y₀.left a]
  refine le_iInf₂ fun b hb => w427529 ?_
  have hr : 0 < (a - b) / 2 := by linarith [mem_Iio.1 hb]
  rw [show b = a - (a - b) / 2 - (a - b) / 2 by ring]
  generalize (a - b) / 2 = r at hr ⊢
  have key : ∀ n, r ^ 2 * rel (f (x₀.step a)) (y₀.step (a - r - r)) ≤
      dist (x n) x₀ ^ 2 + dist (y n) y₀ ^ 2 := fun n => by
    have e₁ := w178012 x₀ (x n) a hr
    rw [dist_comm] at e₁
    have := (w668624 (f (x₀.step a)) _ (y₀.step (a - r - r))).trans <| add_le_add
      ((w895721 _ (h n (a - r))).trans (w757108 hf w994276 _ _)) le_rfl
    linarith [mul_le_mul_of_nonneg_left this (sq_nonneg r), w178012 (y n) y₀ (a - r) hr]
  have lim := ((tendsto_iff_dist_tendsto_zero.1 hx).pow 2).add
    ((tendsto_iff_dist_tendsto_zero.1 hy).pow 2)
  nlinarith [ge_of_tendsto' (by simpa using lim) key, pow_pos hr 2]

theorem w551802 {x y : w560912 L} {R : ℝ} (hx : v804745 x R) (hy : v804745 y R)
    (h : ∀ a, x.step a ≤ y.step a) : dist x y ^ 2 ≤ 2 * R * (y.v463997 - x.v463997) := by
  refine (w542077 hx hy).1.trans_eq ?_
  rw [w734201 x y, w858248 x y, ← integral_sub (w495244 x y) (w811940 x y)]
  exact congrArg _ (integral_congr_ae ((w307289 h).mono fun p hp =>
    (abs_of_nonpos (sub_nonpos.2 hp)).trans (neg_sub _ _)))

theorem w813828 {x y : w560912 L} {R : ℝ≥0} (hy : v804745 y R) :
    dist x (x.v311397 R) ≤ 2 * dist x y := by
  have hl : dist (y.v311397 R) (x.v311397 R) ≤ dist y x := by simpa using (w743507 R).dist_le_mul y x
  rw [hy.w630759] at hl
  linarith [dist_triangle x y (x.v311397 R), dist_comm x y]

theorem w296011 (x : w560912 L) {A B : ℝ≥0} (h : A ≤ B) :
    dist x (x.v311397 B) ≤ 2 * dist x (x.v311397 A) :=
  w813828 ((w750666 x A).mono (by exact_mod_cast h))

theorem w075250 {x : w560912 L} {R : ℝ} : v804745 x R ↔
    (∀ a, (const (-R) : w560912 L).step a ≤ x.step a) ∧ ∀ a, x.step a ≤ (const R : w560912 L).step a := by
  constructor
  · intro hx
    refine ⟨fun a => ?_, fun a => ?_⟩ <;> rw [w683294] <;> split_ifs with ha <;>
      simp_all [hx.low a, hx.high a]
  · exact fun ⟨h₁, h₂⟩ => ⟨fun a ha => by simpa [w747297 ha] using h₁ a,
      fun a ha => by simpa [w185575 ha] using h₂ a⟩

theorem v804745.w592254 {x : w560912 L} {R : ℝ} (h : v804745 x R) (hR : 0 ≤ R) :
    w225675 x ≤ R * √(v296260 L) := by
  rw [← Real.sqrt_sq hR, ← Real.sqrt_mul (sq_nonneg R)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt (w757145 (h.low (-R) le_rfl) h.high))

theorem w567045 {J : Type*} (s : Finset J) {V y : w560912 L} {z : J → w560912 L}
    (pos : ∀ a, ∑ j ∈ s, w530770 (v777704 (V.step a)) (z j) ≤ w530770 (v777704 (V.step a)) y)
    (hm : y.v463997 = ∑ j ∈ s, (z j).v463997) (h : w530770 V y ≤ ∑ j ∈ s, w530770 V (z j)) (a : ℝ) :
    w530770 (v777704 (V.step a)) y ≤ ∑ j ∈ s, w530770 (v777704 (V.step a)) (z j) := by
  have hint := fun w : w560912 L => w527455 V w
  have hsum := integrable_finsetSum s fun j _ => hint (z j)
  let g : ℝ → ℝ := fun c => w530770 (v777704 (V.step c)) y - ∑ j ∈ s, w530770 (v777704 (V.step c)) (z j)
  have hg : g = fun c => (w530770 (v777704 (V.step c)) y - if c ≤ 0 then y.v463997 else 0) -
      ∑ j ∈ s, (w530770 (v777704 (V.step c)) (z j) - if c ≤ 0 then (z j).v463997 else 0) := by
    funext c
    by_cases hc : c ≤ 0 <;> simp [g, hc, hm, Finset.sum_sub_distrib]
  have g_nonneg : 0 ≤ g := fun c => sub_nonneg.2 (pos c)
  have w834850 : g =ᵐ[volume] 0 := by
    refine (integral_eq_zero_iff_of_nonneg g_nonneg (by rw [hg]; exact (hint y).sub hsum)).1
      (le_antisymm ?_ (integral_nonneg g_nonneg))
    rw [hg, integral_sub (hint y) hsum, integral_finsetSum s fun j _ => hint (z j)]
    simp only [← w447700]
    linarith
  have hcont : Continuous fun u : w560912 L => w530770 u y - ∑ j ∈ s, w530770 u (z j) := by
    unfold w530770 w225675
    fun_prop
  by_contra w713276
  obtain ⟨c, hc, hcU⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 <|
    ((hcont.tendsto _).comp (w646039 V a)).eventually_ne
      (sub_pos.2 (not_le.1 w713276)).ne'
  have := measure_mono_null hcU (ae_iff.1 w834850)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
  linarith [mem_Iio.1 hc]

end w560912
end w357961
