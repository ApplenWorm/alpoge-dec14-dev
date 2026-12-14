import P.M12102

namespace w595962

open w242173.K Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g → ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

private theorem w181531 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {Φ : E → F} {e : E}
    (hΦ : AnalyticAt ℂ Φ e) (hinj : ∀ v, fderiv ℂ Φ e v = 0 → v = 0) :
    ∃ r : F → E, AnalyticAt ℂ r (Φ e) ∧ ∀ᶠ y in 𝓝 e, r (Φ y) = y := by
  have := FiniteDimensional.complete ℂ E
  have := FiniteDimensional.complete ℂ F
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (fderiv ℂ Φ e : E →ₗ[ℂ] F)
    (LinearMap.ker_eq_bot'.2 hinj)
  let L' : F →L[ℂ] E := LinearMap.toContinuousLinearMap L
  have hA : AnalyticAt ℂ (L' ∘ Φ) e := (L'.analyticAt _).comp hΦ
  have hD : HasStrictFDerivAt (L' ∘ Φ) ((ContinuousLinearEquiv.refl ℂ E : E ≃L[ℂ] E) : E →L[ℂ] E) e := by
    refine (L'.hasStrictFDerivAt.comp e hΦ.hasStrictFDerivAt).congr_fderiv ?_
    ext v
    exact LinearMap.congr_fun hL v
  have hS := (hD.toOpenPartialHomeomorph _).analyticAt_symm' hD.mem_toOpenPartialHomeomorph_source hA
    hD.hasFDerivAt.fderiv
  exact ⟨(hD.toOpenPartialHomeomorph _).symm ∘ L', AnalyticAt.comp hS (L'.analyticAt _), hD.eventually_left_inverse⟩

private theorem w100347.w377926 (h : w100347 f Λ) (R : ℝ) : ∃ T : Set (ℂ × (Fin g → ℂ)), IsCompact T ∧
    ∀ x, ‖x‖ < R → (∃ z, ∃ a : ℂ, x = a • f z) → ∃ y ∈ T, y.1 • f y.2 = x := by
  obtain ⟨K, hK, w007448⟩ := h.compact
  obtain ⟨m, hm, w895501⟩ := hK.exists_forall_le' h.differentiable.continuous.norm.continuousOn
    fun z _ => norm_pos_iff.2 (h.ne_zero z)
  refine ⟨Metric.closedBall 0 (R / m) ×ˢ K, (isCompact_closedBall _ _).prod hK, ?_⟩
  rintro _ hx ⟨z, a, rfl⟩
  obtain ⟨w, hw, hzw⟩ := w007448 z
  obtain ⟨c, hc⟩ := (h.fibre z w).2 hzw
  rw [hc, smul_smul] at hx ⊢
  refine ⟨(a * c, w), ⟨?_, hw⟩, rfl⟩
  rw [mem_closedBall_zero_iff, le_div_iff₀ hm]
  exact (mul_le_mul_of_nonneg_left (w895501 w hw) (norm_nonneg _)).trans ((norm_smul _ _).ge.trans hx.le)

omit [Fintype ι] in
private theorem w100347.v984805 (h : w100347 f Λ) : Continuous fun y : ℂ × (Fin g → ℂ) => y.1 • f y.2 :=
  continuous_fst.smul (h.differentiable.continuous.comp continuous_snd)

omit [Fintype ι] in
private theorem w100347.w725406 (h : w100347 f Λ) {w z : Fin g → ℂ} {c a : ℂ} (hc : c ≠ 0)
    (hz : a • f z = c • f w) {N : Set (ℂ × (Fin g → ℂ))} (hN : N ∈ 𝓝 (c, w)) :
    ∀ᶠ y in 𝓝 (a, z), ∃ y' ∈ N, y'.1 • f y'.2 = y.1 • f y.2 := by
  have ha : a ≠ 0 := fun e => smul_ne_zero hc (h.ne_zero w) (by rw [← hz, e, zero_smul])
  have hΛ : z - w ∈ Λ := (h.fibre z w).1 ⟨a⁻¹ * c, by rw [mul_smul, ← hz, inv_smul_smul₀ ha]⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.ne_zero w)
  have w802658 : f w i ≠ 0 := hi
  have hf : Continuous fun u => f u i := (continuous_apply i).comp h.differentiable.continuous
  have hshift : Continuous fun y : ℂ × (Fin g → ℂ) => y.2 - (z - w) := continuous_snd.sub continuous_const
  have hden : f (z - (z - w)) i ≠ 0 := by rwa [sub_sub_cancel]
  have hcd : ContinuousAt (fun y : ℂ × (Fin g → ℂ) => f (y.2 - (z - w)) i) (a, z) := (hf.comp hshift).continuousAt
  have hθ : ContinuousAt (fun y : ℂ × (Fin g → ℂ) => (y.1 * f y.2 i / f (y.2 - (z - w)) i, y.2 - (z - w))) (a, z) :=
    ((continuous_fst.mul (hf.comp continuous_snd)).continuousAt.div hcd hden).prodMk
      hshift.continuousAt
  have w107972 : (a * f z i / f (z - (z - w)) i, z - (z - w)) = (c, w) := by
    have := congrFun hz i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [sub_sub_cancel, this, mul_div_cancel_right₀ _ w802658]
  filter_upwards [hθ.preimage_mem_nhds (show N ∈ 𝓝 (_, _) by rwa [w107972]), hcd.eventually_ne hden] with y hy hy1
  refine ⟨_, hy, ?_⟩
  obtain ⟨b, hb⟩ := (h.fibre y.2 (y.2 - (z - w))).2 (by rwa [sub_sub_cancel])
  have w521748 : f y.2 i = b * f (y.2 - (z - w)) i := congrFun hb i
  dsimp only
  rw [w521748, ← mul_assoc, mul_div_cancel_right₀ _ hy1, mul_smul, ← hb]

private theorem w100347.w392783 (h : w100347 f Λ) (w : Fin g → ℂ) {c : ℂ} (hc : c ≠ 0)
    {N : Set (ℂ × (Fin g → ℂ))} (hN : N ∈ 𝓝 (c, w)) :
    ∀ᶠ x in 𝓝 (c • f w), (∃ z, ∃ a : ℂ, x = a • f z) → ∃ y ∈ N, y.1 • f y.2 = x := by
  obtain ⟨T, hT, w318454⟩ := h.w377926 (‖c • f w‖ + 1)
  let V := interior {y : ℂ × (Fin g → ℂ) | ∃ y' ∈ N, y'.1 • f y'.2 = y.1 • f y.2}
  have w005232 := ((hT.diff (isOpen_interior : IsOpen V)).image h.v984805).isClosed
  have hx0 : c • f w ∉ (fun y : ℂ × (Fin g → ℂ) => y.1 • f y.2) '' (T \ V) := by
    rintro ⟨y, hy, e⟩
    exact hy.2 (mem_interior_iff_mem_nhds.2 (h.w725406 hc e hN))
  filter_upwards [w005232.isOpen_compl.mem_nhds hx0,
    continuous_norm.continuousAt.eventually_lt continuousAt_const (lt_add_one ‖c • f w‖)] with x hx hR hcone
  obtain ⟨y, hy, rfl⟩ := w318454 x hR hcone
  have hV : y ∈ V := not_not.1 fun hV => hx ⟨y, ⟨hy, hV⟩, rfl⟩
  have := interior_subset hV
  exact this

theorem w100347.w196662 (h : w100347 f Λ) (w : Fin g → ℂ) {c : ℂ} (hc : c ≠ 0) :
    ∃ (p : (ι → ℂ) → Fin g → ℂ) (q : (ι → ℂ) → ℂ), AnalyticAt ℂ p (c • f w) ∧ AnalyticAt ℂ q (c • f w) ∧
      p (c • f w) = w ∧ ∀ᶠ x in 𝓝 (c • f w), (∃ z, ∃ a : ℂ, x = a • f z) → x = q x • f (p x) := by
  have hf : AnalyticAt ℂ f w :=
    w605986 isOpen_univ h.differentiable.differentiableOn w (Set.mem_univ w)
  have hD := (hasFDerivAt_fst (𝕜 := ℂ) (p := (c, w))).smul
    ((h.differentiable w).hasFDerivAt.comp (c, w) hasFDerivAt_snd)
  obtain ⟨r, hr, w573582⟩ := w181531 (Φ := fun y : ℂ × (Fin g → ℂ) => y.1 • f y.2) (e := (c, w))
    (analyticAt_fst.smul (AnalyticAt.comp hf analyticAt_snd)) (by
      rintro ⟨a, t⟩ w573381
      rw [show fderiv ℂ (fun y : ℂ × (Fin g → ℂ) => y.1 • f y.2) (c, w) = _ from hD.fderiv] at w573381
      have hrel : c • fderiv ℂ f w t + a • f w = 0 := by simpa using w573381
      have ht : t = 0 := h.w808836 w t (c⁻¹ * -a) (by
        rw [mul_smul, neg_smul, ← eq_neg_of_add_eq_zero_left hrel, inv_smul_smul₀ hc])
      have ha : a = 0 := by simpa [ht, h.ne_zero w] using hrel
      rw [ha, ht, Prod.mk_zero_zero])
  refine ⟨fun x => (r x).2, fun x => (r x).1, analyticAt_snd.comp hr, analyticAt_fst.comp hr,
    congrArg Prod.snd w573582.self_of_nhds, ?_⟩
  filter_upwards [h.w392783 w hc w573582] with x hx hcone
  obtain ⟨y, hy, rfl⟩ := hx hcone
  rw [show r (y.1 • f y.2) = y from hy]

theorem w100347.w942095 (h : w100347 f Λ) : IsClosed {x | ∃ z, ∃ a : ℂ, x = a • f z} := by
  refine isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨T, hT, w318454⟩ := h.w377926 (‖x‖ + 1)
  obtain ⟨y, -, rfl⟩ := closure_minimal (fun u hu => w318454 u hu.1 hu.2) (hT.image h.v984805).isClosed
    ((isOpen_lt continuous_norm continuous_const).inter_closure ⟨lt_add_one ‖x‖, hx⟩)
  exact ⟨y.2, y.1, rfl⟩

end w595962
