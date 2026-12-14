import P.M61363

noncomputable section

open Filter Topology

namespace w439130.w772194.w438592.w564264.w302041

theorem w181144 {n : ℕ} {f : v506607 n × ℂ → ℂ} {x : v506607 n} {t c : ℂ}
    (hf : ContDiffAt ℂ 1 f (x, t)) (hc : HasDerivAt (fun s => f (x, s)) c t) (hc0 : c ≠ 0)
    (h0 : f (x, t) = 0) :
    ∃ φ : v506607 n → ℂ, φ x = t ∧ DifferentiableAt ℂ φ x ∧ ∀ᶠ ξ in 𝓝 x, f (ξ, φ ξ) = 0 := by
  set D := fderiv ℂ f (x, t) with w134855
  have hD : HasStrictFDerivAt f D (x, t) := hf.hasStrictFDerivAt one_ne_zero
  have w058356 : D ((0 : v506607 n), (1 : ℂ)) = c := by
    have h1 : HasDerivAt (fun s : ℂ => ((x, s) : v506607 n × ℂ)) ((0 : v506607 n), (1 : ℂ)) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    exact (hD.hasFDerivAt.comp_hasDerivAt t h1).unique hc
  have hsplit : ∀ (u : v506607 n) (s : ℂ), D (u, s) = D (u, 0) + s * c := by
    intro u s
    have : ((u, s) : v506607 n × ℂ) = (u, 0) + s • ((0 : v506607 n), (1 : ℂ)) := by ext <;> simp
    rw [this, map_add, map_smul, w058356, smul_eq_mul]
  set Φ' : (v506607 n × ℂ) →L[ℂ] (v506607 n × ℂ) := (ContinuousLinearMap.fst ℂ (v506607 n) ℂ).prod D
    with w763155
  set Ψ : (v506607 n × ℂ) →L[ℂ] (v506607 n × ℂ) := (ContinuousLinearMap.fst ℂ (v506607 n) ℂ).prod
      (c⁻¹ • (ContinuousLinearMap.snd ℂ (v506607 n) ℂ -
        (D.comp (ContinuousLinearMap.inl ℂ (v506607 n) ℂ)).comp (ContinuousLinearMap.fst ℂ (v506607 n) ℂ)))
    with hΨ
  have hleft : Function.LeftInverse Ψ Φ' := by
    rintro ⟨u, s⟩
    simp only [w763155, hΨ, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.inl_apply, smul_eq_mul]
    rw [hsplit u s]
    ext
    · rfl
    · simp only
      field_simp
      ring
  have hright : Function.RightInverse Ψ Φ' := by
    rintro ⟨u, r⟩
    simp only [w763155, hΨ, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.inl_apply, smul_eq_mul]
    rw [hsplit]
    ext
    · rfl
    · simp only
      field_simp
      ring
  set e := ContinuousLinearEquiv.equivOfInverse Φ' Ψ hleft hright
  have hΦ : HasStrictFDerivAt (fun p : v506607 n × ℂ => (p.1, f p))
      (e : (v506607 n × ℂ) →L[ℂ] (v506607 n × ℂ)) (x, t) :=
    hasStrictFDerivAt_fst.prodMk hD
  have himage : (((x, t) : v506607 n × ℂ).1, f (x, t)) = (x, 0) := by simp [h0]
  refine ⟨fun ξ => (hΦ.localInverse _ _ _ (ξ, 0)).2, ?_, ?_, ?_⟩
  · have h := hΦ.localInverse_apply_image
    rw [himage] at h
    simp only
    rw [h]
  · have hψ : DifferentiableAt ℂ (hΦ.localInverse _ _ _) (x, 0) := by
      have h := hΦ.to_localInverse.differentiableAt
      rwa [himage] at h
    have w660186 : DifferentiableAt ℂ (fun ξ : v506607 n => ((ξ, 0) : v506607 n × ℂ)) x :=
      differentiableAt_id.prodMk (differentiableAt_const _)
    exact (hψ.comp x w660186).snd
  · have w000881 := hΦ.eventually_right_inverse
    rw [himage] at w000881
    have htend : Tendsto (fun ξ : v506607 n => ((ξ, 0) : v506607 n × ℂ)) (𝓝 x) (𝓝 (x, 0)) :=
      (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [htend.eventually w000881] with ξ hξ
    have h1 := congrArg Prod.fst hξ
    have h2 := congrArg Prod.snd hξ
    simp only at h1 h2
    have w286148 : hΦ.localInverse _ _ _ (ξ, 0) = (ξ, (hΦ.localInverse _ _ _ (ξ, 0)).2) :=
      Prod.ext h1 rfl
    rw [← w286148]
    exact h2

end w439130.w772194.w438592.w564264.w302041
