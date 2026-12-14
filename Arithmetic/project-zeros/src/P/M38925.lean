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

theorem w100375 (z : M.F) (θ a : ℝ) : (w390207 z θ).step a = z.step (⌈a⌉ - θ) := by
  simp [w390207]

theorem w438480 (z : M.F) (θ : ℝ) (n : ℕ) : w327685 ((w390207 z θ).v311397 n) n := by
  refine ⟨fun a => ?_, ?_, ?_⟩ <;> simp only [w560912.w664324, w100375, Int.ceil_intCast, NNReal.coe_natCast]
  · have e : ∀ k : ℤ, (a ≤ k) = (((⌈a⌉ : ℤ) : ℝ) ≤ k) := fun k => by rw [Int.cast_le, Int.ceil_le]
    simp only [← Int.cast_natCast (R := ℝ) n, ← Int.cast_neg, e]
  · simp
  · split_ifs <;> first | rfl | linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]

theorem w588927 {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (A : ℝ≥0) (a : ℝ) :
    (z.v311397 A).step a ≤ (z'.v311397 A).step a := by
  simp only [w560912.w664324]
  split_ifs <;> simp [h a]

theorem w645522 (z : M.F) {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (n : ℕ) :
    w225675 ((w390207 z θ).v311397 n) ≤ √M.v296260 + (w225675 z + √M.v296260) := by
  have h₁ : dist ((w390207 z θ).v311397 n) 0 ≤ dist (w390207 z θ) 0 := by
    have := (w560912.w743507 (L := M.Sub Unit) n).dist_le_mul (w390207 z θ) 0
    rwa [(w560912.w072133.mono (n : ℝ≥0).coe_nonneg).w630759, NNReal.coe_one, one_mul] at this
  have h₂ : dist (w390207 z θ) (z.v933416 θ) ≤ 1 * √M.v296260 := (dist_comm _ _).trans_le (w560912.w756577 one_pos _)
  have h₃ : dist (z.v933416 θ) z ≤ θ * √M.v296260 :=
    w560912.w363269 hθ.1.le le_rfl fun a => z.anti (by linarith [hθ.1])
  show dist _ 0 ≤ √M.v296260 + (dist z 0 + √M.v296260)
  linarith [mul_le_of_le_one_left (Real.sqrt_nonneg M.v296260) hθ.2, dist_triangle (w390207 z θ) (z.v933416 θ) 0,
    dist_triangle (z.v933416 θ) z 0]

namespace w657597
variable (𝔟 : w657597 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem w534824 {z : M.F} {R : ℕ} (hz : w327685 z R) : 𝔟.v748064 g z = 𝔟.w625229 g z R := by
  rw [𝔟.w684994 hg (w093234 hz), w625229, intervalIntegral.integral_congr_ae
    (g := fun _ => w322504.w553964 (M := M) (𝔟.w324956 g (2 * R) ⊓ w022620 z R) - R * 𝔟.v857391) (.of_forall fun a ha => ?_)]
  · simp
  rw [Set.uIoc_of_le (by linarith)] at ha
  have key : ∀ i : Fin (2 * R), z.step (a - (i : ℕ)) = z.step (R - (i : ℕ)) := fun i => by
    have c : ⌈a - ((i : ℕ) : ℝ)⌉ = (R : ℤ) - (i : ℕ) := by
      rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith [ha.1, ha.2]
    rw [hz.1, c]; push_cast; rfl
  simp only [w582301, w545655, w022620, key]

theorem w766881 {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) : 𝔟.v748064 g z ≤ 𝔟.v748064 g z' :=
  le_of_tendsto_of_tendsto' (𝔟.w318974 hg z) (𝔟.w318974 hg z') fun q =>
    div_le_div_of_nonneg_right (𝔟.w919777 h q) q.cast_nonneg

theorem w895169 : 𝔟.v748064 g 0 = 0 :=
  tendsto_nhds_unique (𝔟.w318974 hg 0) (by simp [w657597.w314344])

theorem w499987 (z : M.F) : Tendsto (fun n : ℕ => 𝔟.v748064 g (z.v311397 n)) atTop (𝓝 (𝔟.v748064 g z)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (by simpa only [mul_zero] using (w560912.w829514 z).const_mul √𝔟.v857391))
  rw [Real.dist_eq, dist_comm z]
  exact 𝔟.w090779 hg _ _

theorem w058208 (z : M.F) (n : ℕ) :
    𝔟.v748064 g (z.v311397 n) = ∫ θ in (0 : ℝ)..1, 𝔟.v748064 g ((w390207 z θ).v311397 n) := by
  have hw : (z.v311397 n).v804745 ((n : ℕ) : ℝ) := NNReal.coe_natCast n ▸ w560912.w750666 z n
  have w321856 : (∫ θ in (0 : ℝ)..1, (𝔟.w582301 g (2 * n) (z.v311397 n) (n - θ) - n * 𝔟.v857391)) =
      ∫ a in (n - 1 : ℝ)..n, (𝔟.w582301 g (2 * n) (z.v311397 n) a - n * 𝔟.v857391) := by
    simpa only [sub_zero] using
      intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
        (fun a => 𝔟.w582301 g (2 * n) (z.v311397 n) a - n * 𝔟.v857391) (n : ℝ)
  rw [𝔟.w684994 hg hw, ← w321856]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (1 : ℝ))] with θ h₁ hθ
  rw [Set.uIoc_of_le zero_le_one] at hθ
  obtain ⟨hθ₀, hθ₁⟩ := hθ
  have w425588 : θ < 1 := lt_of_le_of_ne hθ₁ h₁
  have key : ∀ i : Fin (2 * n),
      (z.v311397 n).step (n - θ - (i : ℕ)) = ((w390207 z θ).v311397 n).step (n - (i : ℕ)) := fun i => by
      have hi : ((i : ℕ) : ℝ) + 1 ≤ 2 * n := by exact_mod_cast i.2
      have hi₀ : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
      have c : ⌈(n : ℝ) - ((i : ℕ) : ℝ)⌉ = (n : ℤ) - (i : ℕ) := by
        rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
      simp only [w560912.w664324, w100375, NNReal.coe_natCast, c]
      split_ifs <;> first | (exfalso; linarith) | (push_cast; congr 1; ring)
  rw [𝔟.w534824 hg (w438480 z θ n), w625229]
  simp only [w582301, w545655, w022620, key]

theorem w515362 (z : M.F) : 𝔟.v748064 g z = ∫ θ in (0 : ℝ)..1, 𝔟.v748064 g (w390207 z θ) := by
  refine tendsto_nhds_unique (𝔟.w499987 hg z)
    ((tendsto_congr fun n => (𝔟.w058208 hg z n).symm).1 ?_)
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => √𝔟.v857391 * (√M.v296260 + (w225675 z + √M.v296260))) (.of_forall fun n => ?_)
    (.of_forall fun n => .of_forall fun θ hθ => ?_) intervalIntegrable_const
    (.of_forall fun θ _ => 𝔟.w499987 hg _)
  · refine (Monotone.measurable fun θ θ' h =>
      𝔟.w766881 hg (w588927 (fun a => ?_) n)).aestronglyMeasurable
    rw [w100375, w100375]
    exact z.anti (by linarith)
  · rw [Set.uIoc_of_le zero_le_one] at hθ
    have := 𝔟.w090779 hg ((w390207 z θ).v311397 n) 0
    rw [𝔟.w895169 hg, sub_zero, ← Real.norm_eq_abs] at this
    exact this.trans (mul_le_mul_of_nonneg_left (w645522 z hθ n) (Real.sqrt_nonneg _))

theorem w336376 {z : M.F} (h₀ : ∀ a ≤ 0, z.step a = ⊤) (h₁ : ∀ a > 1, z.step a = ⊥) :
    𝔟.v748064 g z = w530770 (w560912.v777704 (𝔟.v892529 (w110438 g))) z := by
  have hz : z.v804745 ((1 : ℕ) : ℝ) :=
    ⟨fun a ha => h₀ a (by push_cast at ha; linarith), fun a ha => h₁ a (by exact_mod_cast ha)⟩
  have supp : Function.support (fun a => val (𝔟.v892529 (w110438 g) ⊓ z.step a) -
      if a ≤ 0 then val (𝔟.v892529 (w110438 g)) else 0) ⊆ Set.Ioc 0 1 := Function.support_subset_iff'.2 fun a hn => by
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hn
    rcases hn with h | h
    · rw [h₀ a h, inf_top_eq, ite_eq_left h, sub_self]
    · rw [h₁ a h, inf_bot_eq, w694147.val_bot, ite_eq_right (by linarith), sub_zero]
  rw [𝔟.w684994 hg hz, w560912.w881173, ← intervalIntegral.integral_eq_integral_of_support_subset supp]
  simp only [Nat.cast_one, sub_self, one_mul]
  refine intervalIntegral.integral_congr_ae (.of_forall fun a ha => ?_)
  rw [Set.uIoc_of_le zero_le_one] at ha
  show 𝔟.w545655 g (1 + 1) _ - _ = _
  rw [𝔟.w324075 hg (q := 1) (by simp only [Nat.cast_one]; exact h₀ _ (by linarith [ha.2])),
    𝔟.w500662 hg, ite_eq_right (by linarith [ha.1]), w322504.w230914]
  simp

end w657597

theorem w569116.w628424 (c : w569116 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) (q : ℕ) :
    Integrable (fun a => (c.step a).w446744 g z q - if a ≤ 0 then z.v463997 * q else 0) ∧
    w530770 (w459726 z q) (c.w324956 g hg q) - w530770 (w459726 (0 : M.F) q) (c.w324956 g hg q) =
      ∫ a, ((c.step a).w446744 g z q - if a ≤ 0 then z.v463997 * q else 0) := by
  have hm : (w459726 z q).v463997 - (w459726 (0 : M.F) q).v463997 = z.v463997 * q := by
    have := w657597.w838609 hg ⊤ z q
    rwa [w657597.w446744, w657597.w494597 _ hg, w800802, w044525 _ (w560912.v777704 ⊤), w044525 _ (w560912.v777704 ⊤), w560912.w259590,
      w560912.w259590, w560912.w259590] at this
  have e : ∀ a, (c.step a).w446744 g z q - (if a ≤ 0 then z.v463997 * q else 0) =
      (w530770 (w560912.v777704 ((c.w324956 g hg q).step a)) (w459726 z q) - if a ≤ 0 then (w459726 z q).v463997 else 0) -
      (w530770 (w560912.v777704 ((c.w324956 g hg q).step a)) (w459726 (0 : M.F) q) - if a ≤ 0 then (w459726 (0 : M.F) q).v463997 else 0) :=
    fun a => by
      rw [w657597.w446744, w569116.w324956, w023178.w120855, w044525 (w459726 z q), w044525 (w459726 (0 : M.F) q)]
      split_ifs <;> linarith
  have i₁ := w560912.w527455 (c.w324956 g hg q) (w459726 z q)
  have i₂ := w560912.w527455 (c.w324956 g hg q) (w459726 (0 : M.F) q)
  simp only [e]
  refine ⟨i₁.sub i₂, ?_⟩
  rw [integral_sub i₁ i₂, ← w560912.w447700, ← w560912.w447700, w044525 (w459726 z q),
    w044525 (w459726 (0 : M.F) q)]

theorem w569116.w046079 (c : w569116 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) :
    Tendsto (fun q : ℕ => ∫ a, ((c.step a).w446744 g z q - if a ≤ 0 then z.v463997 * q else 0) / q) atTop
      (𝓝 (c.v748064 g z)) := by
  obtain ⟨⟨lo, hlo⟩, hi, hhi⟩ := And.intro c.low c.high
  obtain ⟨R, hR, top, bot⟩ : ∃ R : ℝ, 0 < R ∧ (∀ a ≤ -R, c.step a = w657597.const ⊤) ∧
      ∀ a ≥ R, c.step a = w657597.const ⊥ := ⟨|lo| + |hi| + 1, by positivity,
    fun a ha => le_antisymm (w657597.v186788.2 fun e => by rw [w657597.w951173]; exact le_top)
      (by rw [← hlo]; exact c.anti (by linarith [neg_abs_le lo, abs_nonneg hi])),
    fun a ha => le_antisymm (by rw [← hhi]; exact c.anti (by linarith [le_abs_self hi, abs_nonneg lo]))
      (w657597.v186788.2 fun e => by rw [w657597.w068711]; exact bot_le)⟩
  have out : ∀ (q : ℕ) a, a ∉ Set.Icc (-R) R →
      (c.step a).w446744 g z q - (if a ≤ 0 then z.v463997 * q else 0) = 0 := fun q a ha => by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ha
    rcases ha with ha | ha
    · rw [top a ha.le, w657597.w838609 hg, w560912.w259590, ite_eq_left (by linarith), sub_self]
    · rw [bot a ha.le, w657597.w838609 hg, w560912.w390320, w468558, zero_mul, ite_eq_right (by linarith),
        sub_self]
  have w375114 : ∀ (q : ℕ) a, |(c.step a).w446744 g z q / q| ≤ √M.v296260 * w225675 z := fun q a => by
    have := (c.step a).w308309 hg z 0 q
    rw [w657597.w314344, zero_div, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (c.step a).w650788) dist_nonneg)
  have lim : c.v748064 g z = ∫ a, ((c.step a).v748064 g z - if a ≤ 0 then z.v463997 else 0) := by
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
    rcases lt_or_gt_of_ne ha with h | h <;> simp [h, h.le, h.not_ge]
  rw [lim]
  refine tendsto_integral_of_dominated_convergence
    ((Set.Icc (-R) R).indicator fun _ => √M.v296260 * w225675 z + |z.v463997|)
    (fun q => ((c.w628424 hg z q).1.div_const _).aestronglyMeasurable)
    ((integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc)
    (fun q => .of_forall fun a => ?_) (.of_forall fun a => ?_)
  · by_cases ha : a ∈ Set.Icc (-R) R
    · rw [Set.indicator_of_mem ha, Real.norm_eq_abs, sub_div]
      refine (abs_sub _ _).trans (add_le_add (w375114 q a) ?_)
      split_ifs <;> rcases eq_or_ne (q : ℝ) 0 with h | h <;> simp [h]
    · rw [Set.indicator_of_notMem ha, out q a ha, zero_div, norm_zero]
  · refine (((c.step a).w318974 hg z).sub_const (if a ≤ 0 then z.v463997 else 0)).congr'
      ((eventually_ne_atTop 0).mono fun q hq => ?_)
    dsimp only
    split_ifs <;> simp [sub_div, hq]

end w904492
end w357961
