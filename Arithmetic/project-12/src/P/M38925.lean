module

public import P.M49649

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w904492
variable {K : Type} [Field K] {M : w322504.{0} K}

abbrev w390207 (z : M.F) (θ : ℝ) : M.F := (z.v933416 θ).v189190 1 0 one_pos

theorem w100375 (z : M.F) (θ a : ℝ) : (w390207 z θ).step a = z.step (⌈a⌉ - θ) := by simp

theorem w438480 (z : M.F) (θ : ℝ) (n : ℕ) : w327685 ((w390207 z θ).v311397 n) n := by
  refine ⟨fun a => ?_, (w560912.w750666 _ n).low _ le_rfl, (w560912.w750666 _ n).high _ (by simp)⟩
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ -n ↔ a ≤ -n := by exact_mod_cast Int.ceil_le (z := -n)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ n ↔ a ≤ n := by exact_mod_cast Int.ceil_le (z := n)
  simp only [w560912.w664324, w100375, NNReal.coe_natCast, low, high, Int.ceil_intCast]

theorem w588927 {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (A : ℝ≥0) (a : ℝ) :
    (z.v311397 A).step a ≤ (z'.v311397 A).step a := by
  simp only [w560912.w664324]
  split_ifs
  exacts [le_rfl, h a, le_rfl]

theorem w645522 (z : M.F) {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (n : ℕ) :
    w225675 ((w390207 z θ).v311397 n) ≤ √M.v296260 + (w225675 z + √M.v296260) := by
  have clip := (w560912.w743507 (n : ℝ≥0)).dist_le_mul (w390207 z θ) 0
  rw [(w560912.w072133.mono (NNReal.coe_nonneg _)).w630759, NNReal.coe_one, one_mul] at clip
  have round := w560912.w756577 (θ := 0) one_pos (z.v933416 θ)
  rw [one_mul, dist_comm] at round
  have const : w225675 ((0 : M.F).v933416 θ) ≤ √M.v296260 := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [w560912.w787464]
    have := w560912.w757145 (x := (w560912.const θ : M.F)) (R := 1)
      (w560912.w747297 (by linarith [hθ.1])) fun a ha => w560912.w185575 (hθ.2.trans_lt ha)
    rwa [one_pow, one_mul] at this
  exact clip.trans ((dist_triangle4 _ (z.v933416 θ) ((0 : M.F).v933416 θ) _).trans
    ((add_assoc _ _ _).trans_le (add_le_add round (add_le_add (w560912.w600814 z 0 θ).le const))))

namespace w657597
variable (𝔟 : w657597 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem w534824 {z : M.F} {R : ℕ} (hz : w327685 z R) : 𝔟.v748064 g z = 𝔟.w625229 g z R := by
  rw [𝔟.w684994 hg (w093234 hz), intervalIntegral.integral_congr_ae (g := fun _ => 𝔟.w625229 g z R)
    (.of_forall fun a ha => ?_)]
  · simp
  rw [Set.uIoc_of_le (by linarith)] at ha
  have step : ∀ i : ℕ, z.step (a - i) = z.step (R - i) := fun i => by
    rw [hz.1, Int.ceil_sub_natCast, show ⌈a⌉ = R from Int.ceil_eq_iff.2 (by exact_mod_cast ha)]
    norm_cast
  simp only [w582301, step]
  rfl

theorem w766881 {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) : 𝔟.v748064 g z ≤ 𝔟.v748064 g z' :=
  le_of_tendsto_of_tendsto' (𝔟.w318974 hg z) (𝔟.w318974 hg z') fun q =>
    div_le_div_of_nonneg_right (𝔟.w919777 h q) q.cast_nonneg

theorem w895169 : 𝔟.v748064 g 0 = 0 :=
  tendsto_nhds_unique (𝔟.w318974 hg 0) (by simp [w314344])

theorem w499987 (z : M.F) : Tendsto (fun n : ℕ => 𝔟.v748064 g (z.v311397 n)) atTop (𝓝 (𝔟.v748064 g z)) := by
  have lim := (w560912.w829514 z).const_mul √𝔟.v857391
  rw [mul_zero] at lim
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim)
  rw [dist_comm]
  exact 𝔟.w090779 hg _ _

theorem w058208 (z : M.F) (n : ℕ) :
    𝔟.v748064 g (z.v311397 n) = ∫ θ in (0 : ℝ)..1, 𝔟.v748064 g ((w390207 z θ).v311397 n) := by
  have flip := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun a => 𝔟.w582301 g (2 * n) (z.v311397 n) a - n * 𝔟.v857391) n
  rw [sub_zero] at flip
  rw [𝔟.w684994 hg (R := n) (w560912.w750666 z n), ← flip]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (1 : ℝ))] with θ h1 hθ
  rw [Set.uIoc_of_le zero_le_one] at hθ
  have lt : θ < 1 := hθ.2.lt_of_ne h1
  rw [𝔟.w534824 hg (w438480 z θ n), w625229, w582301, w545655, w022620]
  congr 4
  funext i
  have hi : ((i : ℕ) : ℝ) + 1 ≤ 2 * n := by exact_mod_cast i.2
  have i0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  simp only [w560912.w664324, w100375, NNReal.coe_natCast]
  rw [ite_eq_right (by linarith), ite_eq_left (by linarith [hθ.1]), ite_eq_right (by linarith),
    ite_eq_left (by linarith), Int.ceil_sub_natCast, Int.ceil_natCast]
  congr 1
  push_cast
  ring

theorem w515362 (z : M.F) : 𝔟.v748064 g z = ∫ θ in (0 : ℝ)..1, 𝔟.v748064 g (w390207 z θ) := by
  refine tendsto_nhds_unique (𝔟.w499987 hg z) ?_
  simp only [𝔟.w058208 hg z]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => √𝔟.v857391 * (√M.v296260 + (w225675 z + √M.v296260))) (.of_forall fun n => ?_)
    (.of_forall fun n => .of_forall fun θ hθ => ?_) intervalIntegrable_const
    (.of_forall fun θ _ => 𝔟.w499987 hg _)
  · refine (Monotone.measurable fun θ θ' h => 𝔟.w766881 hg (w588927 (fun a => ?_) _)).aestronglyMeasurable
    rw [w100375, w100375]
    exact z.anti (sub_le_sub_left h _)
  · rw [Set.uIoc_of_le zero_le_one] at hθ
    have := 𝔟.w090779 hg ((w390207 z θ).v311397 n) 0
    rw [𝔟.w895169 hg, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left (w645522 z hθ n) (Real.sqrt_nonneg _))

theorem w336376 {z : M.F} (h₀ : ∀ a ≤ 0, z.step a = ⊤) (h₁ : ∀ a > 1, z.step a = ⊥) :
    𝔟.v748064 g z = w530770 (w560912.v777704 (𝔟.v892529 (w110438 g))) z := by
  have hz : z.v804745 (1 : ℕ) := ⟨fun a ha => h₀ a (by simp at ha; linarith), fun a ha => h₁ a (by simpa using ha)⟩
  rw [𝔟.w684994 hg hz, w560912.w881173, Nat.cast_one, sub_self,
    intervalIntegral.integral_of_le zero_le_one]
  refine (setIntegral_congr_fun measurableSet_Ioc fun a ha => ?_).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha => ?_)
  · rw [w582301, 𝔟.w324075 hg (q := 1) (h₀ _ (by simpa using ha.2)), 𝔟.w500662 hg,
      ite_eq_right ha.1.not_ge]
    simp [w322504.w230914]
  · rcases le_or_gt a 0 with h | h
    · rw [h₀ a h, inf_top_eq, ite_eq_left h, sub_self]
    · rw [h₁ a (not_le.1 fun h' => ha ⟨h, h'⟩), inf_bot_eq, ite_eq_right h.not_ge, w694147.val_bot, sub_zero]

end w657597

theorem w569116.w628424 (c : w569116 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) (q : ℕ) :
    Integrable (fun a => (c.step a).w446744 g z q - if a ≤ 0 then z.v463997 * q else 0) ∧
    w530770 (w459726 z q) (c.w324956 g hg q) - w530770 (w459726 (0 : M.F) q) (c.w324956 g hg q) =
      ∫ a, ((c.step a).w446744 g z q - if a ≤ 0 then z.v463997 * q else 0) := by
  have mean : (w459726 z q).v463997 - (w459726 (0 : M.F) q).v463997 = z.v463997 * q := by
    have := w657597.w838609 hg ⊤ z q
    rw [w657597.w446744, w657597.w494597 _ hg, w800802, w044525, w044525 (w459726 0 q)] at this
    simpa only [w560912.w226703, w560912.w120078, one_mul] using this
  have e : ∀ a, ((c.step a).w446744 g z q - if a ≤ 0 then z.v463997 * q else 0) =
      (w530770 (w560912.v777704 ((c.w324956 g hg q).step a)) (w459726 z q) - if a ≤ 0 then (w459726 z q).v463997 else 0) -
      (w530770 (w560912.v777704 ((c.w324956 g hg q).step a)) (w459726 0 q) - if a ≤ 0 then (w459726 (0 : M.F) q).v463997 else 0) := by
    intro a
    rw [w657597.w446744, w044525, w044525 (w459726 0 q), ← mean]
    change _ = w530770 (w560912.v777704 ((c.step a).w324956 g q)) _ - _ - (w530770 (w560912.v777704 ((c.step a).w324956 g q)) _ - _)
    split_ifs <;> ring
  simp only [e]
  refine ⟨(w560912.w527455 _ _).sub (w560912.w527455 _ _), ?_⟩
  rw [integral_sub (w560912.w527455 _ _) (w560912.w527455 _ _), ← w560912.w447700, ← w560912.w447700,
    w044525, w044525 (w459726 0 q)]

theorem w569116.w046079 (c : w569116 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) :
    Tendsto (fun q : ℕ => ∫ a, ((c.step a).w446744 g z q - if a ≤ 0 then z.v463997 * q else 0) / q) atTop
      (𝓝 (c.v748064 g z)) := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  have e : c.v748064 g z = ∫ a, ((c.step a).v748064 g z - if a ≤ 0 then z.v463997 else 0) := by
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
    simp only [le_iff_lt_or_eq, show ¬ a = 0 from ha, or_false]
  have div : ∀ q : ℕ, 0 < q → ∀ a, ((c.step a).w446744 g z q - if a ≤ 0 then z.v463997 * q else 0) / q =
      (c.step a).w446744 g z q / q - if a ≤ 0 then z.v463997 else 0 := fun q hq a => by
    rw [sub_div, ite_div, zero_div, mul_div_cancel_right₀ _ (by positivity)]
  rw [e]
  refine tendsto_integral_filter_of_dominated_convergence
    ((Set.Icc (min lo 0) (max hi 1)).indicator fun _ => √M.v296260 * w225675 z + |z.v463997|)
    (.of_forall fun q => ((c.w628424 hg z q).1.div_const _).aestronglyMeasurable) ?_
    ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc) (.of_forall fun a => ?_)
  · filter_upwards [eventually_gt_atTop 0] with q hq
    refine .of_forall fun a => ?_
    by_cases ha : a ∈ Set.Icc (min lo 0) (max hi 1)
    · have w994276 := (c.step a).w308309 hg z 0 q
      rw [w657597.w314344, zero_div, sub_zero] at w994276
      rw [div q hq, Set.indicator_of_mem ha]
      refine (abs_sub _ _).trans (add_le_add (w994276.trans ?_) (by split_ifs <;> simp))
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (c.step a).w650788) dist_nonneg
    rw [Set.indicator_of_notMem ha, norm_le_zero_iff, div_eq_zero_iff]
    left
    rcases not_and_or.1 ha with h | h
    · rw [not_le, lt_min_iff] at h
      have top : c.step a = w657597.const ⊤ :=
        le_antisymm (fun e => le_top.trans (w657597.w951173 e).ge) (hlo ▸ c.anti h.1.le)
      rw [top, w657597.w838609 hg, ite_eq_left h.2.le, w560912.w226703, w560912.w120078, one_mul, sub_self]
    · rw [not_le, max_lt_iff] at h
      have bot : c.step a = w657597.const ⊥ := le_antisymm (hhi ▸ c.anti h.1.le) fun e => (w657597.w068711 e).le.trans bot_le
      rw [bot, w657597.w838609 hg, ite_eq_right (by linarith [h.2]), w560912.w390320, w468558, zero_mul, sub_self]
  · refine (((c.step a).w318974 hg z).sub_const _).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with q hq using (div q hq a).symm

end w904492
end w357961
