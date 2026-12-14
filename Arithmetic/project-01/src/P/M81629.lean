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
    (w994276 : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) (a b : L) : rel (f a) (f b) ≤ rel a b := by
  have h₁ := w994276 a (a ⊓ b) inf_le_left
  have h₂ := w472769 (hf.map_inf_le a b)
  rw [rel, rel]
  linarith

theorem w733645 {f : L → L'} (hf : Monotone f)
    (w994276 : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) {α : Type*} {l : Filter α} [l.NeBot]
    {x : α → w560912 L} {y : α → w560912 L'} {x₀ : w560912 L} {y₀ : w560912 L'} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, f ((x n).step a) ≤ (y n).step a) (a : ℝ) : f (x₀.step a) ≤ y₀.step a := by
  rw [y₀.left a]
  refine le_iInf₂ fun b hb => w427529 ?_
  obtain ⟨r, hr, rfl⟩ : ∃ r > 0, b = a - r - r := ⟨(a - b) / 2, by linarith [mem_Iio.1 hb], by ring⟩
  have bound : ∀ n, r ^ 2 * rel (f (x₀.step a)) (y₀.step (a - r - r)) ≤ dist x₀ (x n) ^ 2 + dist (y n) y₀ ^ 2 := by
    intro n
    have h₁ := w668624 (f (x₀.step a)) (f ((x n).step (a - r))) (y₀.step (a - r - r))
    have h₂ := w757108 hf w994276 (x₀.step a) ((x n).step (a - r))
    have h₃ := w473026 (h n (a - r)) (y₀.step (a - r - r))
    have h₄ := mul_le_mul_of_nonneg_left (h₁.trans (add_le_add h₂ h₃)) (sq_nonneg r)
    linarith [w178012 x₀ (x n) a hr, w178012 (y n) y₀ (a - r) hr]
  have lim : Tendsto (fun n => dist x₀ (x n) ^ 2 + dist (y n) y₀ ^ 2) l (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := x₀)).dist hx).pow 2).add ((hy.dist (tendsto_const_nhds (x := y₀))).pow 2)
  have := ge_of_tendsto' lim bound
  exact nonpos_of_mul_nonpos_right this (by positivity)

theorem w551802 {x y : w560912 L} {R : ℝ} (hx : v804745 x R) (hy : v804745 y R)
    (h : ∀ a, x.step a ≤ y.step a) : dist x y ^ 2 ≤ 2 * R * (y.v463997 - x.v463997) := by
  have e : ∫ p, |p.1 - p.2| ∂w663959 x y = y.v463997 - x.v463997 := by
    rw [w858248 x y, w734201 x y, ← integral_sub (w495244 x y) (w811940 x y)]
    refine integral_congr_ae ((w307289 h).mono fun p hp => ?_)
    simp only [abs_sub_comm p.1, abs_of_nonneg (sub_nonneg.2 hp)]
  exact e ▸ (w542077 hx hy).1

theorem w813828 {x y : w560912 L} {R : ℝ≥0} (hy : v804745 y R) : dist x (x.v311397 R) ≤ 2 * dist x y := by
  have h₁ := (w743507 (L := L) R).dist_le_mul y x
  rw [hy.w630759, NNReal.coe_one, one_mul, dist_comm y x] at h₁
  linarith [dist_triangle x y (x.v311397 R)]

theorem w296011 (x : w560912 L) {A B : ℝ≥0} (h : A ≤ B) : dist x (x.v311397 B) ≤ 2 * dist x (x.v311397 A) :=
  w813828 ((w750666 x A).mono h)

theorem w075250 {x : w560912 L} {R : ℝ} : v804745 x R ↔
    (∀ a, (const (-R) : w560912 L).step a ≤ x.step a) ∧ ∀ a, x.step a ≤ (const R : w560912 L).step a := by
  constructor
  · refine fun h => ⟨fun a => ?_, fun a => ?_⟩ <;> rw [w683294] <;> split_ifs with ha
    exacts [(h.low a ha).ge, bot_le, le_top, (h.high a (not_le.1 ha)).le]
  · exact fun h => ⟨fun a ha => top_unique ((w747297 ha).ge.trans (h.1 a)),
      fun a ha => bot_unique ((h.2 a).trans (w185575 ha).le)⟩

theorem v804745.w592254 {x : w560912 L} {R : ℝ} (h : v804745 x R) (hR : 0 ≤ R) : w225675 x ≤ R * √(v296260 L) := by
  refine (pow_le_pow_iff_left₀ (w603083 x) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt w694147.w009076]
  exact w757145 (h.low _ le_rfl) h.high

theorem w567045 {J : Type*} (s : Finset J) {V y : w560912 L} {z : J → w560912 L}
    (pos : ∀ a, ∑ j ∈ s, w530770 (v777704 (V.step a)) (z j) ≤ w530770 (v777704 (V.step a)) y) (hm : y.v463997 = ∑ j ∈ s, (z j).v463997)
    (h : w530770 V y ≤ ∑ j ∈ s, w530770 V (z j)) (a : ℝ) : w530770 (v777704 (V.step a)) y ≤ ∑ j ∈ s, w530770 (v777704 (V.step a)) (z j) := by
  obtain ⟨w170518, w633877⟩ : ∃ w170518 : w560912 L → ℝ → ℝ,
      ∀ w b, w170518 w b = w530770 (v777704 (V.step b)) w - if b ≤ 0 then w.v463997 else 0 := ⟨_, fun _ _ => rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ → ℝ, ∀ b, ε b = w530770 (v777704 (V.step b)) y - ∑ j ∈ s, w530770 (v777704 (V.step b)) (z j) :=
    ⟨_, fun _ => rfl⟩
  have int : ∀ w, Integrable (w170518 w) := fun w => funext (w633877 w) ▸ w527455 V w
  have eq : ∀ w, ∫ b, w170518 w b = w530770 V w := fun w => by simp only [w633877, ← w447700]
  have split : ε = fun b => w170518 y b - ∑ j ∈ s, w170518 (z j) b := funext fun b => by
    simp only [hε, w633877, hm, Finset.sum_sub_distrib]
    split_ifs <;> simp
  have w212942 : Integrable fun b => ∑ j ∈ s, w170518 (z j) b := integrable_finsetSum s fun j _ => int _
  have w827357 : Integrable ε := split ▸ (int y).sub w212942
  have nonneg : 0 ≤ ε := fun b => hε b ▸ sub_nonneg.2 (pos b)
  have zero : ∫ b, ε b = 0 := by
    refine le_antisymm ?_ (integral_nonneg nonneg)
    rw [split, integral_sub (int _) w212942, integral_finsetSum s fun j _ => int _]
    simpa only [eq, sub_nonpos] using h
  have ae := (integral_eq_zero_iff_of_nonneg nonneg w827357).1 zero
  have cont : ∀ w : w560912 L, Tendsto (fun b => w530770 (v777704 (V.step b)) w) (𝓝[<] a) (𝓝 (w530770 (v777704 (V.step a)) w)) :=
    fun w => ((w491093.comp (Continuous.prodMk_left w)).tendsto _).comp (w646039 V a)
  have w667504 : Tendsto ε (𝓝[<] a) (𝓝 (ε a)) := by
    rw [funext hε]
    exact (cont y).sub (tendsto_finsetSum s fun j _ => cont _)
  have : ε a = 0 := by
    refine tendsto_nhds_unique_of_frequently_eq w667504 tendsto_const_nhds
      ((nhdsLT_basis a).frequently_iff.2 fun l hl => ?_)
    by_contra! w713276
    have := measure_mono_null (s := Ioo l a) (fun b hb => w713276 b hb) ae
    simp [hl.not_ge] at this
  exact (sub_eq_zero.1 (hε a ▸ this)).le

end w560912
end w357961
