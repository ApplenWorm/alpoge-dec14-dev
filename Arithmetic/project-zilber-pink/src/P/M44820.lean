module
public import P.M71376
import P.M59562

@[expose] public section

noncomputable section

namespace w439130.w611278

open MeasureTheory MvPolynomial

private def w084059 {ι : Type} [Fintype ι] {d : ℕ} (a : Fin d → ι → ℂ) :
    (ι → ℂ) →L[ℂ] (Fin d → ℂ) :=
  LinearMap.toContinuousLinearMap (Matrix.of a).mulVecLin

private theorem w724691 {ι : Type} [Fintype ι] {d : ℕ} (a : Fin d → ι → ℂ) (x : ι → ℂ)
    (j : Fin d) : w084059 a x j = ∑ i, a j i * x i := by
  simp [w084059, Matrix.mulVec, dotProduct]

private theorem w191982 {ι : Type} [Fintype ι] {d : ℕ} (a : Fin d → ι → ℂ)
    (x : ι → ℂ) (j : Fin d) : eval x (w316795 a j) = w084059 a x j := by
  simp [w316795, w724691, map_sum]

private theorem w234366 {ι : Type} [Fintype ι] {d : ℕ}
    {f : (Fin d → ι → ℂ) → ℂ} (hf : Differentiable ℂ f) (h : ∃ a, f a ≠ 0) :
    ∀ᵐ a, f a ≠ 0 := by
  let e : (Fin d → ι → ℂ) ≃L[ℂ] (Fin (Module.finrank ℂ (Fin d → ι → ℂ)) → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨a, ha⟩ := h
  have h1 : ∀ᵐ z, f (e.symm z) ≠ 0 :=
    w429382.w803608 (hf.comp e.symm.differentiable)
      ⟨e a, by simpa using ha⟩
  have hmeas : MeasurableSet {a | f a ≠ 0} :=
    (isOpen_ne_fun hf.continuous continuous_const).measurableSet
  have h2 : ∀ᵐ a ∂(Measure.map e.symm volume), f a ≠ 0 :=
    (ae_map_iff e.symm.continuous.measurable.aemeasurable hmeas).2 h1
  have w713276 : Measure.map e.symm (volume : Measure (Fin _ → ℂ)) ≠ 0 :=
    (Measure.map_eq_zero_iff e.symm.continuous.measurable.aemeasurable).not.2 (NeZero.ne _)
  exact (absolutelyContinuous_of_isAddLeftInvariant volume _ w713276).ae_le h2

private theorem w000733 {ι : Type} [Fintype ι] {d : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {D : E →L[ℂ] (ι → ℂ)}
    (hD : Function.Injective D) (hdim : Module.finrank ℂ E ≤ d) :
    ∀ᵐ a : Fin d → ι → ℂ, Function.Injective ((w084059 a).comp D) := by
  classical
  set m := Module.finrank ℂ E
  let b := Module.finBasis ℂ E
  let minor : (Fin d → ι → ℂ) → Matrix (Fin m) (Fin m) ℂ := fun a =>
    Matrix.of fun k l => ∑ i, a (Fin.castLE hdim k) i * D (b l) i
  have hinj : ∀ a, (minor a).det ≠ 0 → Function.Injective ((w084059 a).comp D) := by
    intro a w557112
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    have w575570 : D u = ∑ l, b.repr u l • D (b l) := by
      conv_lhs => rw [← b.sum_repr u]
      rw [map_sum]
      simp only [map_smul]
    have hc : Matrix.mulVec (minor a) (b.repr u) = 0 := by
      ext k
      have hk := congrFun hu (Fin.castLE hdim k)
      simp only [ContinuousLinearMap.comp_apply, w724691, w575570, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
      simp only [Matrix.mulVec, dotProduct, minor, Matrix.of_apply, Pi.zero_apply]
      rw [← hk]
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    have h0 := Matrix.eq_zero_of_mulVec_eq_zero w557112 hc
    exact b.repr.injective (Finsupp.ext fun l => by simpa using congrFun h0 l)
  have hdiff : Differentiable ℂ fun a => (minor a).det := by
    simp only [Matrix.det_apply', minor, Matrix.of_apply]
    fun_prop
  have hex : ∃ a, (minor a).det ≠ 0 := by
    obtain ⟨ψ, hψ⟩ := (D : E →ₗ[ℂ] (ι → ℂ)).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr hD)
    refine ⟨fun j i => if h : (j : ℕ) < m then
      b.coord ⟨j, h⟩ (ψ fun i' => if i = i' then 1 else 0) else 0, ?_⟩
    have w313712 : minor (fun j i => if h : (j : ℕ) < m then
        b.coord ⟨j, h⟩ (ψ fun i' => if i = i' then 1 else 0) else 0) = 1 := by
      ext k l
      have hk := LinearMap.pi_apply_eq_sum_univ ((b.coord k).comp ψ) (D (b l))
      have w837078 : ψ (D (b l)) = b l := by
        simpa using LinearMap.congr_fun hψ (b l)
      simp only [LinearMap.comp_apply, w837078, Module.Basis.coord_apply, Module.Basis.repr_self,
        smul_eq_mul] at hk
      simp only [minor, Matrix.of_apply, Fin.val_castLE, Fin.is_lt, dite_true, Fin.eta,
        Module.Basis.coord_apply]
      rw [Matrix.one_apply]
      rw [Finsupp.single_apply] at hk
      rw [show (if k = l then (1 : ℂ) else 0) = if l = k then 1 else 0 from by
        by_cases w794563 : k = l <;> simp [w794563, eq_comm], hk]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [mul_comm]
    rw [w313712, Matrix.det_one]
    exact one_ne_zero
  filter_upwards [w234366 hdiff hex] with a ha
  exact hinj a ha

private theorem w411414 {E F G : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G] {Φ : E → F} {w₀ : E}
    {D : E →L[ℂ] F}
    (hΦ : HasStrictFDerivAt Φ D w₀) (L : F →L[ℂ] G) (hinj : Function.Injective (L.comp D)) :
    ∃ U ∈ nhds w₀, Set.InjOn (fun w => L (Φ w)) U := by
  obtain ⟨S, hS⟩ := ((L.comp D : E →L[ℂ] G) : E →ₗ[ℂ] G).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hinj)
  let S' : G →L[ℂ] E := LinearMap.toContinuousLinearMap S
  have hstrict : HasStrictFDerivAt (fun w => S' (L (Φ w)))
      ((ContinuousLinearEquiv.refl ℂ E : E ≃L[ℂ] E) : E →L[ℂ] E) w₀ := by
    have w759487 : (S'.comp L).comp D = ((ContinuousLinearEquiv.refl ℂ E : E ≃L[ℂ] E) : E →L[ℂ] E) := by
      ext w
      simpa [S'] using LinearMap.congr_fun hS w
    have h := (S'.comp L).hasStrictFDerivAt.comp w₀ hΦ
    rw [w759487] at h
    exact h
  refine ⟨(hstrict.toOpenPartialHomeomorph _).source,
    (hstrict.toOpenPartialHomeomorph _).open_source.mem_nhds
      hstrict.mem_toOpenPartialHomeomorph_source, fun u hu v w573381 huv => ?_⟩
  refine (hstrict.toOpenPartialHomeomorph _).injOn hu w573381 ?_
  simp only [HasStrictFDerivAt.toOpenPartialHomeomorph_coe]
  exact congrArg S' huv

theorem w516196 : w723302 := by
  intro ι _ P d E _ _ _ Φ V w₀ hV hw hΦ hinj _ hcov hdim
  have hstrict : HasStrictFDerivAt Φ (fderiv ℂ Φ w₀) w₀ :=
    (hΦ.contDiffAt (hV.mem_nhds hw)).hasStrictFDerivAt one_ne_zero
  filter_upwards [w000733 hinj hdim] with a ha
  obtain ⟨U, hU, w936132⟩ := w411414 hstrict (w084059 a) ha
  obtain ⟨O, hO, hsub⟩ := hcov U hU
  refine ⟨O, hO, ?_⟩
  rintro x hx y hy hxy
  obtain ⟨u, hu, rfl⟩ := hsub hx
  obtain ⟨v, w573381, rfl⟩ := hsub hy
  have huv : w084059 a (Φ u) = w084059 a (Φ v) := by
    ext j
    simpa [w191982] using congrFun hxy j
  rw [w936132 hu w573381 huv]

end w439130.w611278
