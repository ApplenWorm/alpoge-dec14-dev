module

public import P.M70919

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w631581.Spec
open w903466 v767560 v287062 w778370
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : w322504.{0} K} {a : w696799 (w921064 p) M}
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X : v287062 a} {lo : ℝ} (S : Spec X lo) (hlo : 0 < lo)
instance : IsFiniteMeasure S.n := S.fin
include hlo

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] S in
theorem v164742 : lo ≤ p * lo :=
  le_mul_of_one_le_left hlo.le (by exact_mod_cast (Fact.out : p.Prime).one_le)

theorem w122668 : w668408 S.n fun x => x⁻¹ := by
  refine .v350086 measurable_inv lo⁻¹ ?_
  filter_upwards [S.supp] with x hx
  exact ⟨inv_nonneg.2 (hlo.trans_le hx.1).le, inv_anti₀ hlo hx.1⟩

theorem w798681 {δ t : ℝ} (ht : t ∈ Icc lo (p * lo)) {ψ} (hψ : w668408 S.n ψ)
    (hs : ∀ᵐ x ∂S.n, ψ x ≠ 0 → x ∈ Ioc (t - δ) t) :
    w219913 X (S.J.I fun x => x⁻¹) (S.J.I ψ) - (w087324 X (S.J.I ψ) - w087324 (S.J.I fun x => x⁻¹) (S.J.I ψ)) / 2
      ≤ (lo ^ 2)⁻¹ * δ * ∫ x, ψ x ∂S.n := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have w846707 := hlo.trans_le ht.1
  set c : ℝ≥0 := (p * t).toNNReal⁻¹
  have hc : (c : ℝ) = (p * t)⁻¹ := by simp [c, (mul_pos hp w846707).le]
  have w167635 : (p * t)⁻¹ * p = t⁻¹ := by field_simp
  have w536034 := (w629964 (n := S.n) (p := p) t).smul c
  have w627666 := w122668 S hlo
  have w046811 := w627666.v121055 w536034 (by
    filter_upwards [S.supp] with x hx
    have hx0 := hlo.trans_le hx.1
    simp only [hc, v791119]
    split_ifs with h
    · rw [w167635]; exact inv_anti₀ hx0 h
    · rw [mul_one]; exact inv_anti₀ hx0 (hx.2.trans (by nlinarith [ht.1])))
  obtain ⟨D, hD⟩ : Le (S.J.I fun x => c * v791119 p t x) X := by
    refine ((S.upper t ht.1).smul c).congr
      (w136838 (S.J.w315389 c (w629964 t) w536034 (.of_forall fun _ => rfl))) ?_
    simpa only [v287062.v464683, c, v287062.v660773,
      inv_mul_cancel₀ (by simp [mul_pos hp w846707] : (p * t).toNNReal ≠ 0)] using w759140 X
  have key := w109553 hD (S.J.w918263 w536034 w046811 w627666 (.of_forall fun x => by ring)) (S.base w627666).symm
    (S.J.compat w536034 hψ) (S.base hψ).symm (S.J.compat w627666 hψ)
  rw [S.J.w530770 w046811 hψ] at key
  have hI := integral_mono_ae (w046811.v154376 hψ) (hψ.v425929.const_mul ((lo ^ 2)⁻¹ * δ)) (by
    filter_upwards [S.supp, hs, hψ.2] with x hx hxs hx0
    rcases eq_or_ne (ψ x) 0 with h | h
    · simp [h]
    obtain ⟨h1, h2⟩ := hxs h
    have hx' := hlo.trans_le hx.1
    refine mul_le_mul_of_nonneg_right ?_ hx0
    simp only [hc, v791119, h2, ↓reduceIte]
    rw [w167635, inv_sub_inv hx'.ne' w846707.ne', div_le_iff₀ (by positivity)]
    have h4 : 1 ≤ (lo ^ 2)⁻¹ * (x * t) := by
      rw [← div_eq_inv_mul, one_le_div (by positivity)]; nlinarith [hx.1, ht.1]
    nlinarith [mul_le_mul_of_nonneg_left h4 (show 0 ≤ δ by linarith)])
  rw [integral_const_mul] at hI
  linarith

theorem v709357 : Le (S.J.I fun x => x⁻¹) X := by
  have w627666 := w122668 S hlo
  have hF := w155430 (v164742 hlo) one_pos S.supp
    (fun φ => w219913 X (S.J.I fun x => x⁻¹) (S.J.I φ) -
      (w087324 X (S.J.I φ) - w087324 (S.J.I fun x => x⁻¹) (S.J.I φ)) / 2)
    (fun φ ψ χ hφ hψ hχ h => by
      have hs := S.J.w918263 hφ hψ hχ (.of_forall h)
      linarith [w914247 hs X (S.J.I fun x => x⁻¹), w225392 hs (S.base hφ) (S.base hψ),
        w225392 hs (S.J.compat hφ w627666) (S.J.compat hψ w627666)])
    (fun δ _ t ht φ hφ hs => w798681 S hlo ht hφ hs) w627666
  beta_reduce at hF
  exact w618679 (S.base w627666) (by linarith)

omit hlo in
theorem w014722 {s : ℝ} (h0 : 0 ≤ s) (hs : s ≤ p * lo) {W} (hX : v874542 X W)
    (h : v874542 (S.J.I (v791119 p s)) W) :
    s * w087324 X W ≤ w087324 (S.J.I (v791119 p s)) W := by
  have := (S.lower s hs).w064953 (w915175 hX _) h
  rwa [w286814, Real.coe_toNNReal _ h0] at this

theorem w921707 {δ t : ℝ} (hδ : δ ∈ Ioo 0 (lo / 2)) (ht : t ∈ Icc lo (p * lo)) {ψ}
    (hψ : w668408 S.n ψ) (hs : ∀ᵐ x ∂S.n, ψ x ≠ 0 → x ∈ Ioc (t - δ) t) :
    w087324 X (S.J.I ψ) - w087324 (S.J.I fun x => x⁻¹) (S.J.I ψ) ≤ (lo / 2 * lo)⁻¹ * δ * ∫ x, ψ x ∂S.n := by
  have hs0 : lo / 2 < t - δ := by linarith [ht.1, hδ.2]
  have w536034 := w629964 (n := S.n) (p := p) (t - δ)
  have w627666 := w122668 S hlo
  have h1 := w014722 S (by linarith) (by linarith [ht.2, hδ.1])
    (S.base hψ).symm (S.J.compat w536034 hψ)
  have e1 : ∫ x, v791119 p (t - δ) x * ψ x ∂S.n = ∫ x, ψ x ∂S.n := integral_congr_ae (by
    filter_upwards [hs] with x hx
    rcases eq_or_ne (ψ x) 0 with h | h
    · simp [h]
    · simp [v791119, not_le.2 (hx h).1])
  rw [S.J.w530770 w536034 hψ, e1] at h1
  have h2 := (le_inv_mul_iff₀ (by linarith)).2 h1
  have hI := integral_mono_ae ((hψ.v425929.const_mul (t - δ)⁻¹).sub (w627666.v154376 hψ))
    (hψ.v425929.const_mul ((lo / 2 * lo)⁻¹ * δ)) (by
    filter_upwards [S.supp, hs, hψ.2] with x hx hxs hx0
    rcases eq_or_ne (ψ x) 0 with h | h
    · simp [h]
    obtain ⟨h3, h4⟩ := hxs h
    have hx' := hlo.trans_le hx.1
    rw [Pi.sub_apply, ← sub_mul]
    refine mul_le_mul_of_nonneg_right ?_ hx0
    rw [inv_sub_inv (by linarith) hx'.ne', div_le_iff₀ (by nlinarith)]
    have h5 : 1 ≤ (lo / 2 * lo)⁻¹ * ((t - δ) * x) := by
      rw [← div_eq_inv_mul, one_le_div (by positivity)]; nlinarith [hx.1]
    nlinarith [mul_le_mul_of_nonneg_left h5 hδ.1.le])
  simp only [Pi.sub_apply] at hI
  rw [integral_sub (hψ.v425929.const_mul _) (w627666.v154376 hψ), integral_const_mul,
    integral_const_mul] at hI
  rw [S.J.w530770 w627666 hψ]
  linarith

theorem w336797 : Eqv (S.J.I fun x => x⁻¹) X := by
  have w627666 := w122668 S hlo
  have h2 : (0 : ℝ) < lo / 2 := by linarith
  have w536034 := w629964 (n := S.n) (p := p) (lo / 2)
  obtain ⟨O, hO⟩ := v709357 S hlo
  have hF := w155430 (v164742 hlo) h2 S.supp
    (fun φ => w087324 X (S.J.I φ) - w087324 (S.J.I fun x => x⁻¹) (S.J.I φ))
    (fun φ ψ χ hφ hψ hχ h => by
      have hs := S.J.w918263 hφ hψ hχ (.of_forall h)
      linarith [w225392 hs (S.base hφ) (S.base hψ),
        w225392 hs (S.J.compat hφ w627666) (S.J.compat hψ w627666)])
    (fun δ hδ t ht φ hφ hs => w921707 S hlo hδ ht hφ hs) w536034
  beta_reduce at hF
  have w323015 := S.J.compat w627666 w536034
  have w483739 := hO.w748853 w323015 (S.base w536034).symm
  have w138616 := w692222 hO
  have h1 := w014722 S h2.le (by linarith [v164742 (p := p) hlo]) w138616 w483739.symm
  have h4 : w087324 X O ≤ 0 := by nlinarith [hO.w087324 w323015 w483739, w902473 (S.J.I (v791119 p (lo / 2))) O]
  refine w972591 (S.base w627666) ?_
  linarith [hO.w087324 (S.base w627666) w138616.symm, hO.w087324 (w863753 (S.J.I fun x => x⁻¹)) hO.1.symm,
    hO.w087324 hO.1 (w863753 O),
    hO.1.w190131, w902473 (S.J.I fun x => x⁻¹) X, w902473 O (S.J.I fun x => x⁻¹), w902473 O X]

end w357961.w080701.w631581.Spec
