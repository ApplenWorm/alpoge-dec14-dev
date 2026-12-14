import P.M96740

noncomputable section

open Set Filter Topology Complex

namespace w439130.w705092.w823593

theorem w813791 : w402060 := by
  intro w062701 w903666 w335322 w570446 w512491 w874647 w511551 w097116 k d Q A Ω v hR u₀ w407711
  obtain ⟨η, L, a, β, w469651⟩ := w874647 k (d + 2) u₀ Q.pos
  obtain ⟨-, O', w494166, hcols⟩ := w511551 k d Q _ L a β w469651
  have w890153 : Continuous fun w : ℂ × w209440 k (d + 2) => w209440.v563462 w.1 w.2 :=
    continuous_iff_continuousAt.2 fun w => ((w335322 k (d + 2)).1 w (mem_univ _)).continuousAt
  have w336326 : exp (η * I) ≠ 0 := exp_ne_zero _
  have hnorm : (w209440.v563462 (exp (η * I)) u₀).v645707 :=
    (((w335322 k (d + 2)).2 u₀ _).2.2.2.1 w336326).2.1.2 w407711
  refine ⟨(fun u => w209440.v563462 (exp (η * I)) u) ⁻¹' O', ?_, ?_⟩
  · exact ((w890153.comp (Continuous.prodMk continuous_const continuous_id)).continuousAt).preimage_mem_nhds w494166
  intro x g hx0 w538510 w139471
  obtain ⟨γ, hγ, hπ, w884442⟩ := w139471
  have w684597 : Continuous A.π :=
    continuous_iff_continuousAt.2 fun z => A.principal.covering.continuousAt (mem_univ _)
  have hxc : Continuous x := by
    have : x = A.π ∘ γ := funext fun θ => (hπ θ).symm
    rw [this]; exact w684597.comp hγ
  have hx2 : x (2 * Real.pi) = x 0 := by rw [← hπ, ← hπ, w884442, A.principal.inv]
  let H : ℝ × ℝ → w767388 k (d + 2) := fun p =>
    ⟨w209440.v563462 (exp (η * p.2 * I)) (x p.1).1,
      (((w335322 k (d + 2)).2 (x p.1).1 _).2.2.2.1 (exp_ne_zero _)).2.2.2 (x p.1).2⟩
  have w069535 : Continuous H := by
    refine Continuous.subtype_mk (w890153.comp (Continuous.prodMk ?_ ?_)) _
    · exact Complex.continuous_exp.comp (((continuous_const.mul
        (Complex.continuous_ofReal.comp continuous_snd))).mul continuous_const)
    · exact continuous_subtype_val.comp (hxc.comp continuous_fst)
  have w152520 : (fun θ => H (θ, 0)) = x := by
    funext θ
    apply Subtype.ext
    simp only [H, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]
    exact ((w335322 k (d + 2)).2 (x θ).1 1).1
  have w049415 : ∀ t, H (2 * Real.pi, t) = H (0, t) := by
    intro t; simp only [H, hx2]
  let x' : ℝ → w767388 k (d + 2) := fun θ => H (θ, 1)
  have w479008 : Continuous x' := w069535.comp (Continuous.prodMk continuous_id continuous_const)
  have w769502 : ∀ θ, (x' θ).1 = w209440.v563462 (exp (η * I)) (x θ).1 := by
    intro θ; simp only [x', H, Complex.ofReal_one, mul_one]
  have w714409 : v296056 A x' g :=
    (w570446 (w767388 k (d + 2)) A g).2 H w069535 w049415 (w152520 ▸ ⟨γ, hγ, hπ, w884442⟩)
  have w235660 : x' 0 ∈ Ω := by
    have hc : Continuous fun t : ℝ => H (0, t) := w069535.comp (Continuous.prodMk continuous_const continuous_id)
    rcases isClopen_iff.1 (hR.1.preimage hc) with h | h
    · have : (0 : ℝ) ∈ (fun t : ℝ => H (0, t)) ⁻¹' Ω := by
        show H (0, 0) ∈ Ω
        rw [show H (0, 0) = x 0 from congrFun w152520 0]; exact hx0
      rw [h] at this; exact this.elim
    · show H (0, 1) ∈ Ω
      have : (1 : ℝ) ∈ (fun t : ℝ => H (0, t)) ⁻¹' Ω := by rw [h]; exact mem_univ _
      exact this
  have hmem : ∀ θ, (x' θ).1 ∈ O' := fun θ => by rw [w769502]; exact w538510 θ
  have w983679 : Continuous fun θ => (x' θ).v717013 :=
    Continuous.subtype_mk (continuous_snd.comp (continuous_subtype_val.comp w479008)) _
  obtain ⟨φ, hφ⟩ := ((w903666 _ _ Q.R.K Q.R.cocycle).1 _ w983679).1.exists
  rw [(hR.2 x' φ g w479008 w235660 hφ w714409).1]
  obtain ⟨col, w009632, w220781⟩ := hcols (x' 0) (hmem 0)
  have hfix := w097116 k (d + 2) Q.R x' L a col φ w469651.1 w479008
    (fun θ => ⟨_, ((hcols (x' θ) (hmem θ)).choose_spec).1⟩) w009632 hφ
  have w873329 : v256363.w891620 φ (Q.ε (x' 0)) (Q.ε (x' 0)) := by
    have h := (w512491 k d Q).2 x' φ w479008 hφ
    have h2 : x' (2 * Real.pi) = x' 0 := w049415 1
    rwa [h2] at h
  refine w062701.flat d (Fin k) (Q.ε (x' 0)) φ col w873329 fun i => ⟨(hfix (col i)).2, ?_⟩
  exact (w220781 (col i) ((w009632.2 i).1)).2.2.1 (hnorm (β (col i)))

end w439130.w705092.w823593
