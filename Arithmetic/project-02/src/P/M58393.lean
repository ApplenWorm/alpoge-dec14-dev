import P.M28213

noncomputable section

open Set Filter Topology Complex

namespace w439130.w705092.w494574.w561867
open v256363 w823593

theorem w513766 : w287217 := by
  intro w265778 w335322 w884387 w418798 w874647 w057630 w993545 w419171 k d n Q A Ω v hR u₀ w407711
  obtain ⟨η, L, a, β, w469651⟩ := w874647 k (d + 2) n u₀ Q.pos
  obtain ⟨O₁, w465270, hcols⟩ := w993545 k d n Q _ L a β w469651
  obtain ⟨O₂, w502098, hclosed⟩ := w419171 k d n Q _ L a β w469651
  have w890153 : Continuous fun w : ℂ × w490443 k (d + 2) n => w.2.v563462 w.1 :=
    continuousOn_univ.1 (w335322 k (d + 2) n).1.continuousOn
  have w336326 : exp (η * I) ≠ 0 := exp_ne_zero _
  have hnorm : (u₀.v563462 (exp (η * I))).v645707 :=
    (((w335322 k (d + 2) n).2 u₀ _).2.2.1 w336326).1.2 w407711
  refine ⟨(fun u : w490443 k (d + 2) n => u.v563462 (exp (η * I))) ⁻¹' (O₁ ∩ O₂), ?_, ?_⟩
  · exact ((w890153.comp (Continuous.prodMk continuous_const continuous_id)).continuousAt).preimage_mem_nhds
      (inter_mem w465270 w502098)
  intro x g hx0 w538510 w139471
  obtain ⟨γ, hγ, hπ, w884442⟩ := w139471
  have w684597 : Continuous A.π :=
    continuous_iff_continuousAt.2 fun z => A.principal.covering.continuousAt (mem_univ _)
  have hxc : Continuous x := by
    have : x = A.π ∘ γ := funext fun θ => (hπ θ).symm
    rw [this]; exact w684597.comp hγ
  have hx2 : x (2 * Real.pi) = x 0 := by rw [← hπ, ← hπ, w884442, A.principal.inv]
  let H : ℝ × ℝ → w514595 k (d + 2) n := fun p =>
    ⟨(x p.1).1.v563462 (exp (η * p.2 * I)),
      (((w335322 k (d + 2) n).2 (x p.1).1 _).2.2.1 (exp_ne_zero _)).2.1.2 (x p.1).2⟩
  have w069535 : Continuous H := by
    refine Continuous.subtype_mk (w890153.comp (Continuous.prodMk ?_ ?_)) _
    · exact Complex.continuous_exp.comp (((continuous_const.mul
        (Complex.continuous_ofReal.comp continuous_snd))).mul continuous_const)
    · exact continuous_subtype_val.comp (hxc.comp continuous_fst)
  have w152520 : (fun θ => H (θ, 0)) = x := by
    funext θ
    apply Subtype.ext
    simp only [H, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]
    exact ((w335322 k (d + 2) n).2 (x θ).1 1).1
  have w049415 : ∀ t, H (2 * Real.pi, t) = H (0, t) := by
    intro t; simp only [H, hx2]
  let x' : ℝ → w514595 k (d + 2) n := fun θ => H (θ, 1)
  have w479008 : Continuous x' := w069535.comp (Continuous.prodMk continuous_id continuous_const)
  have w769502 : ∀ θ, (x' θ).1 = (x θ).1.v563462 (exp (η * I)) := by
    intro θ; simp only [x', H, Complex.ofReal_one, mul_one]
  have w714409 : v296056 A x' g :=
    (w265778.w081456 (w514595 k (d + 2) n) A g).2 H w069535 w049415 (w152520 ▸ ⟨γ, hγ, hπ, w884442⟩)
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
  have hmem : ∀ θ, (x' θ).1 ∈ O₁ ∩ O₂ := fun θ => by rw [w769502]; exact w538510 θ
  have w904810 : Continuous (Q.all ∘ x') := (w884387 k d n Q).1.comp w479008
  obtain ⟨φ, hφ⟩ := ((w265778.w535803 _ _ Q.R'.K Q.R'.cocycle).1 _ w904810).1.exists
  rw [(hR.2 x' φ g w479008 w235660 hφ w714409).1]
  obtain ⟨col, w009632⟩ := (hcols (x' 0) (hmem 0).1).1
  have hfix := w057630 _ Q.R' (Q.all ∘ x') L a col φ w469651.1.1 w904810
    (fun θ => (hcols (x' θ) (hmem θ).1).1) w009632 hφ
  have w873329 : w891620 φ (Q.ε' (x' 0)) (Q.ε' (x' 0)) := by
    have h := (w418798 k d n Q).2 x' φ w479008 hφ
    have h2 : x' (2 * Real.pi) = x' 0 := w049415 1
    rwa [h2] at h
  exact w265778.w246779.flat (d + n) (Fin k) (Q.ε' (x' 0)) φ col w873329 fun i =>
    ⟨(hfix (col i)).2, fun w => (hclosed (x' 0) (hmem 0).2 col w009632).1 hnorm i w⟩

end w439130.w705092.w494574.w561867
