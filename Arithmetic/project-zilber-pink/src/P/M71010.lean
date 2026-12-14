module

public import P.M27767

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
open Filter Topology
namespace w883580
open w357961 w903466 v767560

variable {𝔏 : Type} [w694147 𝔏] (v : w877358 𝔏)

theorem w012616 {x u : w560912 𝔏} (hx : x.v463997 = 0) (hu : u.v463997 = 0) (hu0 : u ≠ 0)
    (h : w316019 v u x = 0) {T : ℝ≥0} (w404670 : 0 < T) (hT : w225675 x ≤ T * w225675 u) :
    dist x (T • u) ^ 2 - dist (v.v885041 x) (v.v885041 (T • u)) ^ 2 ≤ w225675 x ^ 2 := by
  have w000959 : (T • u).v463997 = 0 := by rw [w560912.w064075, hu, mul_zero]
  have hn : 0 < w225675 u := lt_of_le_of_ne (w603083 u) (fun h0 => hu0 (w196176.mp h0.symm))
  have w735590 : (0 : ℝ) < T := w404670
  have w108647 : v.b u (v.v885041 (T • u)) = T * w225675 u ^ 2 := by
    have h1 := v.w110835 T 0 u (v.v885041 (T • u))
    rw [w560912.w352774, w775584 v w000959, w889675] at h1
    have h2 : (T : ℝ) * v.b u (v.v885041 (T • u)) = (T : ℝ) * (T * w225675 u ^ 2) := by rw [← h1]; ring
    exact mul_left_cancel₀ w735590.ne' h2
  have hbx : v.b u (v.v885041 x) = w530770 u x := by unfold w316019 at h; linarith
  have hl := w091262 v hu (v.w453492 x x).2.1 (v.w453492 (T • u) (T • u)).2.1
  rw [hbx, w108647] at hl
  have hA := (abs_le.mp hl).1
  have hcs : w530770 u x ≤ w225675 u * w225675 x := le_trans (le_abs_self _) (w248048 u x)
  have hB : 0 ≤ (T : ℝ) * w225675 u ^ 2 - w530770 u x := by nlinarith [w603083 x]
  have hD : dist x (T • u) ^ 2 = w225675 x ^ 2 + (T : ℝ) ^ 2 * w225675 u ^ 2 - 2 * T * w530770 u x := by
    rw [v758105, w889675, w659468, w044525 x u]; ring
  have hAB : (T : ℝ) * w225675 u ^ 2 - w530770 u x ≤ w225675 u * dist (v.v885041 x) (v.v885041 (T • u)) := by linarith
  have hsq := mul_self_le_mul_self hB hAB
  have key : w225675 u ^ 2 * ((T : ℝ) ^ 2 * w225675 u ^ 2 - 2 * T * w530770 u x) ≤
      w225675 u ^ 2 * dist (v.v885041 x) (v.v885041 (T • u)) ^ 2 := by
    nlinarith [sq_nonneg (w530770 u x)]
  have w362322 := le_of_mul_le_mul_left key (by positivity)
  rw [hD]
  linarith

theorem w551942 {x u : w560912 𝔏} (hx : x.v463997 = 0) (hu : u.v463997 = 0) (hu0 : u ≠ 0)
    (h : w316019 v u x = 0) {T : ℝ} (w857782 : 1 ≤ T) (hT : w225675 x ≤ T * w225675 u) :
    dist (v.v885041 (w281695 x (T.toNNReal • u) T⁻¹)) (w281695 (v.v885041 x) (v.v885041 (T.toNNReal • u)) T⁻¹) ^ 2 ≤
      T⁻¹ * w225675 x ^ 2 := by
  have w404670 : (0 : ℝ) < T := by linarith
  have w536135 : ((T.toNNReal : ℝ≥0) : ℝ) = T := Real.coe_toNNReal T w404670.le
  have hs : T⁻¹ ∈ Set.Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr w404670.le, inv_le_one_of_one_le₀ w857782⟩
  have w000959 : (T.toNNReal • u).v463997 = 0 := by rw [w560912.w064075, hu, mul_zero]
  have hg : (w281695 x (T.toNNReal • u) T⁻¹).v463997 = 0 := by
    rw [w918220 _ _ hs, w560912.w115079, w560912.w064075, w560912.w064075, hx, w000959]; ring
  have w621878 := w773463 (v.v885041 x) (v.v885041 (T.toNNReal • u)) (v.v885041 (w281695 x (T.toNNReal • u) T⁻¹)) hs
  have h1 : dist (v.v885041 (w281695 x (T.toNNReal • u) T⁻¹)) (v.v885041 x) ≤ T⁻¹ * dist x (T.toNNReal • u) := by
    have := (v.w453492 (w281695 x (T.toNNReal • u) T⁻¹) x).1
    rw [w738729 hg, w738729 hx, dist_comm (w281695 x (T.toNNReal • u) T⁻¹) x,
      w525881 _ _ hs] at this
    exact this
  have h2 : dist (v.v885041 (w281695 x (T.toNNReal • u) T⁻¹)) (v.v885041 (T.toNNReal • u)) ≤
      (1 - T⁻¹) * dist x (T.toNNReal • u) := by
    have := (v.w453492 (w281695 x (T.toNNReal • u) T⁻¹) (T.toNNReal • u)).1
    rw [w738729 hg, w738729 w000959, w038080 _ _ hs] at this
    exact this
  have w328243 := w012616 v hx hu hu0 h (T := T.toNNReal) (Real.toNNReal_pos.mpr w404670)
    (by rw [w536135]; exact hT)
  have w158765 := mul_self_le_mul_self dist_nonneg h1
  have w009678 := mul_self_le_mul_self dist_nonneg h2
  have hs1 : 0 ≤ 1 - T⁻¹ := sub_nonneg.mpr hs.2
  have hss : 0 ≤ T⁻¹ * (1 - T⁻¹) := mul_nonneg hs.1 hs1
  have w427851 := mul_le_mul_of_nonneg_left w328243 hss
  have hA := mul_le_mul_of_nonneg_left w158765 hs1
  have hC := mul_le_mul_of_nonneg_left w009678 hs.1
  have hx2 : 0 ≤ T⁻¹ * T⁻¹ * w225675 x ^ 2 := by positivity
  nlinarith

theorem w140217 {p p' u : w560912 𝔏} (hp : p.v463997 = 0) (hp' : p'.v463997 = 0) (hu : u.v463997 = 0)
    (h : w316019 v u p = 0) (h' : w316019 v u p' = 0) :
    dist (v.v885041 (p ⊞₂ u)) (v.v885041 (p' ⊞₂ u)) ≤ dist (v.v885041 p) (v.v885041 p') := by
  by_cases hu0 : u = 0
  · subst hu0
    rw [w360789, w360789]
  have hn : 0 < w225675 u := lt_of_le_of_ne (w603083 u) (fun h0 => hu0 (w196176.mp h0.symm))
  have hbound : ∀ {x : w560912 𝔏}, x.v463997 = 0 → w316019 v u x = 0 → ∀ T : ℝ, 1 ≤ T → w225675 x ≤ T * w225675 u →
      dist (v.v885041 (x ⊞₂ u)) (w281695 (v.v885041 x) (v.v885041 (T.toNNReal • u)) T⁻¹) ≤ (T⁻¹ + √(T⁻¹)) * w225675 x := by
    intro x hx hd T w857782 hT
    have w404670 : (0 : ℝ) < T := by linarith
    have hs : T⁻¹ ∈ Set.Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr w404670.le, inv_le_one_of_one_le₀ w857782⟩
    have w728137 : T⁻¹.toNNReal * T.toNNReal = 1 := by
      apply NNReal.eq
      rw [NNReal.coe_mul, Real.coe_toNNReal _ hs.1, Real.coe_toNNReal _ w404670.le, NNReal.coe_one]
      exact inv_mul_cancel₀ w404670.ne'
    have w702938 : w281695 x (T.toNNReal • u) T⁻¹ = (1 - T⁻¹).toNNReal • x ⊞₂ u := by
      rw [w918220 _ _ hs, smul_smul, w728137, one_smul]
    have w752278 := w551942 v hx hu hu0 hd w857782 hT
    rw [w702938] at w752278
    have hc : ((1 - T⁻¹).toNNReal • x ⊞₂ u).v463997 = 0 := by
      rw [w560912.w115079, w560912.w064075, hx, hu]; ring
    have w046396 : (x ⊞₂ u).v463997 = 0 := by rw [w560912.w115079, hx, hu]; ring
    have h1 : dist (v.v885041 (x ⊞₂ u)) (v.v885041 ((1 - T⁻¹).toNNReal • x ⊞₂ u)) ≤ T⁻¹ * w225675 x := by
      have := (v.w453492 (x ⊞₂ u) ((1 - T⁻¹).toNNReal • x ⊞₂ u)).1
      rw [w738729 w046396, w738729 hc] at this
      refine this.trans ((w933315 _ _ _ _).trans ?_)
      rw [dist_self, add_zero]
      have hr := w903466.w373261 (1 : ℝ≥0) (1 - T⁻¹).toNNReal x
      rw [one_smul, NNReal.coe_one, Real.coe_toNNReal _ (sub_nonneg.mpr hs.2),
        show (1 : ℝ) - (1 - T⁻¹) = T⁻¹ by ring, abs_of_nonneg hs.1] at hr
      rw [hr]
      exact le_rfl
    have h2 : dist (v.v885041 ((1 - T⁻¹).toNNReal • x ⊞₂ u)) (w281695 (v.v885041 x) (v.v885041 (T.toNNReal • u)) T⁻¹) ≤
        √(T⁻¹) * w225675 x := by
      have := Real.sqrt_le_sqrt w752278
      rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_mul hs.1, Real.sqrt_sq (w603083 x)] at this
    calc dist (v.v885041 (x ⊞₂ u)) (w281695 (v.v885041 x) (v.v885041 (T.toNNReal • u)) T⁻¹)
        ≤ dist (v.v885041 (x ⊞₂ u)) (v.v885041 ((1 - T⁻¹).toNNReal • x ⊞₂ u)) +
          dist (v.v885041 ((1 - T⁻¹).toNNReal • x ⊞₂ u)) (w281695 (v.v885041 x) (v.v885041 (T.toNNReal • u)) T⁻¹) :=
          dist_triangle _ _ _
      _ ≤ T⁻¹ * w225675 x + √(T⁻¹) * w225675 x := add_le_add h1 h2
      _ = (T⁻¹ + √(T⁻¹)) * w225675 x := by ring
  have w137697 : ∀ T : ℝ, max 1 (max (w225675 p / w225675 u) (w225675 p' / w225675 u)) ≤ T →
      dist (v.v885041 (p ⊞₂ u)) (v.v885041 (p' ⊞₂ u)) ≤
        dist (v.v885041 p) (v.v885041 p') + (T⁻¹ + √(T⁻¹)) * (w225675 p + w225675 p') := by
    intro T hT
    have w857782 : 1 ≤ T := le_trans (le_max_left _ _) hT
    have w404670 : (0 : ℝ) < T := by linarith
    have hs : T⁻¹ ∈ Set.Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr w404670.le, inv_le_one_of_one_le₀ w857782⟩
    have w337249 : w225675 p ≤ T * w225675 u := by
      have : w225675 p / w225675 u ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
      rwa [div_le_iff₀ hn] at this
    have w182142 : w225675 p' ≤ T * w225675 u := by
      have : w225675 p' / w225675 u ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
      rwa [div_le_iff₀ hn] at this
    have w747348 := hbound hp h T w857782 w337249
    have w583709 := hbound hp' h' T w857782 w182142
    have w462446 := w232291 (v.v885041 p) (v.v885041 (T.toNNReal • u)) (v.v885041 p') (v.v885041 (T.toNNReal • u)) hs
    rw [dist_self, mul_zero, add_zero] at w462446
    have w579870 := dist_nonneg (x := v.v885041 p) (y := v.v885041 p')
    have w361782 := mul_nonneg hs.1 w579870
    calc dist (v.v885041 (p ⊞₂ u)) (v.v885041 (p' ⊞₂ u))
        ≤ dist (v.v885041 (p ⊞₂ u)) (w281695 (v.v885041 p) (v.v885041 (T.toNNReal • u)) T⁻¹) +
          dist (w281695 (v.v885041 p) (v.v885041 (T.toNNReal • u)) T⁻¹) (w281695 (v.v885041 p') (v.v885041 (T.toNNReal • u)) T⁻¹) +
          dist (w281695 (v.v885041 p') (v.v885041 (T.toNNReal • u)) T⁻¹) (v.v885041 (p' ⊞₂ u)) := dist_triangle4 _ _ _ _
      _ ≤ (T⁻¹ + √(T⁻¹)) * w225675 p + (1 - T⁻¹) * dist (v.v885041 p) (v.v885041 p') +
          (T⁻¹ + √(T⁻¹)) * w225675 p' := by
          rw [dist_comm (w281695 (v.v885041 p') (v.v885041 (T.toNNReal • u)) T⁻¹) (v.v885041 (p' ⊞₂ u))]
          exact add_le_add (add_le_add w747348 w462446) w583709
      _ ≤ dist (v.v885041 p) (v.v885041 p') + (T⁻¹ + √(T⁻¹)) * (w225675 p + w225675 p') := by nlinarith
  have hlim : Tendsto (fun T : ℝ => dist (v.v885041 p) (v.v885041 p') + (T⁻¹ + √(T⁻¹)) * (w225675 p + w225675 p')) atTop
      (𝓝 (dist (v.v885041 p) (v.v885041 p'))) := by
    have h1 : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have h2 : Tendsto (fun T : ℝ => √(T⁻¹)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp h1
      simpa [Function.comp_def, Real.sqrt_zero] using this
    have := ((h1.add h2).mul_const (w225675 p + w225675 p')).const_add (dist (v.v885041 p) (v.v885041 p'))
    simpa using this
  exact ge_of_tendsto hlim (eventually_atTop.2 ⟨_, w137697⟩)

end w883580
