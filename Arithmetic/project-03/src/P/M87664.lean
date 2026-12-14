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
theorem v164742 : lo ≤ p * lo := le_mul_of_one_le_left hlo.le (by exact_mod_cast (Fact.out : p.Prime).one_le)
theorem w122668 : w668408 S.n fun x => x⁻¹ :=
  .v350086 measurable_inv lo⁻¹ (S.supp.mono fun _ hx =>
    ⟨inv_nonneg.2 (hlo.le.trans hx.1), inv_anti₀ hlo hx.1⟩)

theorem w798681 {δ t : ℝ} (ht : t ∈ Icc lo (p * lo)) {ψ} (hψ : w668408 S.n ψ)
    (hs : ∀ᵐ x ∂S.n, ψ x ≠ 0 → x ∈ Ioc (t - δ) t) :
    w219913 X (S.J.I fun x => x⁻¹) (S.J.I ψ) - (w087324 X (S.J.I ψ) - w087324 (S.J.I fun x => x⁻¹) (S.J.I ψ)) / 2 ≤
      (lo ^ 2)⁻¹ * δ * ∫ x, ψ x ∂S.n := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have w846707 : 0 < t := hlo.trans_le ht.1
  have hz := S.w122668 hlo
  let c : ℝ≥0 := (p * t).toNNReal⁻¹
  have hc : (c : ℝ) = (p * t)⁻¹ := by simp only [c, NNReal.coe_inv, Real.coe_toNNReal _ (mul_pos hp w846707).le]
  have hr := (w629964 (n := S.n) (p := p) t).smul c
  have w505982 : (fun x => c * v791119 p t x) ≤ᵐ[S.n] fun x => x⁻¹ := S.supp.mono fun x hx => by
    have hx0 := hlo.trans_le hx.1
    simp only [v791119, hc]
    split_ifs with h
    · rw [mul_inv_rev, inv_mul_cancel_right₀ hp.ne']
      exact inv_anti₀ hx0 h
    · rw [mul_one]
      exact inv_anti₀ hx0 (hx.2.trans (mul_le_mul_of_nonneg_left ht.1 hp.le))
  have hle := (S.upper t ht.1).smul c
  rw [v287062.v464683, inv_mul_cancel₀ (Real.toNNReal_pos.2 (mul_pos hp w846707)).ne', v287062.v660773] at hle
  obtain ⟨D, hD⟩ := hle.congr (w136838 (S.J.w315389 c (w629964 t) hr (.of_forall fun _ => rfl))) (w759140 X)
  have hC := S.J.w918263 hr (hz.v121055 hr w505982) hz (.of_forall fun x => by ring)
  have h := w109553 hD hC (S.base hz).symm (S.J.compat hr hψ) (S.base hψ).symm (S.J.compat hz hψ)
  rw [S.J.w530770 (hz.v121055 hr w505982) hψ] at h
  refine (sub_le_iff_le_add'.2 h).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_ae ((hz.v121055 hr w505982).v154376 hψ) (hψ.v425929.const_mul _) ?_
  filter_upwards [hs, S.supp, hψ.2] with x h₁ h₂ h₃
  by_cases h0 : ψ x = 0
  · simp [h0]
  refine mul_le_mul_of_nonneg_right ?_ h₃
  obtain ⟨h₄, h₅⟩ := h₁ h0
  have hx0 := hlo.trans_le h₂.1
  rw [v791119, ite_eq_left h₅, hc, mul_inv_rev, inv_mul_cancel_right₀ hp.ne', inv_sub_inv hx0.ne' w846707.ne',
    inv_mul_eq_div]
  refine div_le_div₀ (by linarith) (by linarith) (by positivity) ?_
  rw [sq]
  exact mul_le_mul h₂.1 ht.1 hlo.le hx0.le

theorem v709357 : Le (S.J.I fun x => x⁻¹) X := by
  have hz := S.w122668 hlo
  refine w618679 (S.base hz) (sub_nonpos.1 (w155430 (v164742 hlo) one_pos S.supp
    (fun ψ => w219913 X (S.J.I fun x => x⁻¹) (S.J.I ψ) - (w087324 X (S.J.I ψ) - w087324 (S.J.I fun x => x⁻¹) (S.J.I ψ)) / 2)
    (fun φ ψ χ hφ hψ hχ h => ?_) (fun δ _ t ht ψ hψ hs => S.w798681 hlo ht hψ hs) hz))
  have hs := S.J.w918263 hφ hψ hχ (.of_forall h)
  have h₁ := w914247 hs X (S.J.I fun x => x⁻¹)
  have h₂ := w225392 hs (S.base hφ) (S.base hψ)
  have h₃ := w225392 hs (S.J.compat hφ hz) (S.J.compat hψ hz)
  linarith

omit hlo in
theorem w014722 {s : ℝ} (h0 : 0 ≤ s) (hs : s ≤ p * lo) {W} (hX : v874542 X W) (h : v874542 (S.J.I (v791119 p s)) W) :
    s * w087324 X W ≤ w087324 (S.J.I (v791119 p s)) W := by
  have := (S.lower s hs).w064953 (w915175 hX _) h
  rwa [w286814, Real.coe_toNNReal _ h0] at this

theorem w921707 {δ t : ℝ} (hδ : δ ∈ Ioo 0 (lo / 2)) (ht : t ∈ Icc lo (p * lo)) {ψ} (hψ : w668408 S.n ψ)
    (hs : ∀ᵐ x ∂S.n, ψ x ≠ 0 → x ∈ Ioc (t - δ) t) :
    w087324 X (S.J.I ψ) - w087324 (S.J.I fun x => x⁻¹) (S.J.I ψ) ≤ (lo / 2 * lo)⁻¹ * δ * ∫ x, ψ x ∂S.n := by
  have hz := S.w122668 hlo
  have hs0 : lo / 2 < t - δ := by linarith [hδ.2, ht.1]
  have hs1 : 0 < t - δ := by linarith
  have h₁ := S.w014722 hs1.le (by linarith [hδ.1, ht.2]) (S.base hψ).symm (S.J.compat (w629964 _) hψ)
  rw [← le_inv_mul_iff₀ hs1, S.J.w530770 (w629964 _) hψ, ← integral_const_mul] at h₁
  have i₁ := ((w629964 (n := S.n) (p := p) (t - δ)).v154376 hψ).const_mul (t - δ)⁻¹
  refine (sub_le_sub_right h₁ _).trans ?_
  rw [S.J.w530770 hz hψ, ← integral_sub i₁ (hz.v154376 hψ), ← integral_const_mul]
  refine integral_mono_ae (i₁.sub (hz.v154376 hψ)) (hψ.v425929.const_mul _) ?_
  filter_upwards [hs, S.supp, hψ.2] with x h₁ h₂ h₃
  by_cases h0 : ψ x = 0
  · simp [h0]
  obtain ⟨h₄, h₅⟩ := h₁ h0
  have hx0 := hlo.trans_le h₂.1
  rw [v791119, ite_eq_right h₄.not_ge, one_mul, ← sub_mul]
  refine mul_le_mul_of_nonneg_right ?_ h₃
  rw [inv_sub_inv hs1.ne' hx0.ne', inv_mul_eq_div]
  exact div_le_div₀ hδ.1.le (by linarith) (by positivity) (mul_le_mul hs0.le h₂.1 hlo.le hs1.le)

theorem w336797 : Eqv (S.J.I fun x => x⁻¹) X := by
  have hz := S.w122668 hlo
  have a₁ : w668408 S.n fun _ => 1 := .const zero_le_one
  have h₁ := w155430 (v164742 hlo) (half_pos hlo) S.supp
    (fun ψ => w087324 X (S.J.I ψ) - w087324 (S.J.I fun x => x⁻¹) (S.J.I ψ)) (fun φ ψ χ hφ hψ hχ h => by
      have hs := S.J.w918263 hφ hψ hχ (.of_forall h)
      have h₂ := w225392 hs (S.base hφ) (S.base hψ)
      have h₃ := w225392 hs (S.J.compat hφ hz) (S.J.compat hψ hz)
      linarith) (fun δ hδ t ht ψ hψ hs => S.w921707 hlo hδ ht hψ hs) a₁
  obtain ⟨O, hO⟩ := S.v709357 hlo
  have w970075 : ∀ {ψ}, w668408 S.n ψ → v874542 O (S.J.I ψ) := fun hψ => hO.w748853 (S.J.compat hz hψ) (S.base hψ).symm
  have h₂ := hO.w087324 (S.J.compat hz a₁) (w970075 a₁)
  have h₃ := S.w014722 (half_pos hlo).le ((half_le_self hlo.le).trans (v164742 hlo)) (w692222 hO)
    (w970075 (w629964 _)).symm
  have h₄ : Eqv (S.J.I (v791119 p (lo / 2))) (S.J.I fun _ => 1) := S.J.v048702 a₁ (w629964 _) (S.supp.mono fun x hx => by
    rw [v791119, ite_eq_right ((half_lt_self hlo).trans_le hx.1).not_ge])
  rw [w885603 h₄ (w759140 O), w902473 (S.J.I _) O] at h₃
  have h₅ : w087324 X O ≤ 0 := by
    by_contra h
    linarith [mul_pos (half_pos hlo) (not_le.1 h)]
  have h₆ := hO.w087324 hO.1 (w863753 O)
  have h₇ := w494490 (w970075 hz) (by linarith [hO.1.w190131])
  exact v107752 (w626175 (w863753 _)) (w059087 hO (w759140 _) h₇ (w759140 _))

end w357961.w080701.w631581.Spec
