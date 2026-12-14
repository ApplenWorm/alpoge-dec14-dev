import Mathlib

set_option autoImplicit false
noncomputable section
open Filter Topology Metric MeasureTheory UniformSpace Polynomial
open scoped InnerProductSpace
namespace w675311.w776185.v999912
section alg
variable {S V : Type} [NormedAddCommGroup S] [NormedAddCommGroup V] [NormedSpace ℂ V]
theorem w526941 [NormedSpace ℂ S] (ρ : S →ₗ[ℂ] V) {X : S →L[ℂ] S} {Y : V →L[ℂ] V} (h : ∀ s, ρ (X s) = Y (ρ s)) (q : ℂ[X]) (s : S) : ρ (aeval X q s) = aeval Y q (ρ s) := by
  induction q using Polynomial.induction_on generalizing s with
  | C a =>
    rw [aeval_C, aeval_C]
    exact map_smul ρ a s
  | add p q hp hq =>
    rw [map_add, map_add]
    exact (map_add ρ _ _).trans (congrArg₂ (· + ·) (hp s) (hq s))
  | monomial m a ih =>
    rw [pow_succ, ← mul_assoc, map_mul (aeval X), map_mul (aeval Y), aeval_X, aeval_X]
    exact (ih (X s)).trans (congrArg _ (h s))
variable [InnerProductSpace ℂ S]
theorem w989953 (X : S →L[ℂ] S) (q : ℂ[X]) : aeval (X.toLinearMap : Module.End ℂ S) q = (aeval X q).toLinearMap :=
  aeval_algHom_apply ({ ContinuousLinearMap.toLinearMapRingHom with commutes' := fun _ => rfl } : (S →L[ℂ] S) →ₐ[ℂ] Module.End ℂ S) X q
theorem w578772 {ι : Type} {l : Filter ι} {t : ι → S} {a : S} (h : Tendsto (fun j => (t j : Completion S)) l (𝓝 (a : Completion S))) : Tendsto t l (𝓝 a) :=
  (Completion.isUniformInducing_coe S).isInducing.tendsto_nhds_iff.2 h
theorem w163803 {D D' : Module.End ℂ S} (h : ∀ u v, ⟪D u, v⟫_ℂ = ⟪u, D' v⟫_ℂ) {t : ℕ → S} {s a : S} (h1 : Tendsto t atTop (𝓝 s)) (h2 : Tendsto (fun j => D (t j)) atTop (𝓝 a)) : D s = a :=
  ext_inner_right ℂ fun v => (h s v).trans (tendsto_nhds_unique (h1.inner tendsto_const_nhds) ((h2.inner tendsto_const_nhds).congr fun j => h (t j) v))
theorem w504888 {t : ℕ → S} {u : Completion S} (h : Tendsto (fun j => (t j : Completion S)) atTop (𝓝 u)) : Tendsto (fun p : ℕ × ℕ => t p.1 - t p.2) atTop (𝓝 0) := by
  refine w578772 ?_
  rw [← prod_atTop_atTop_eq, Completion.coe_zero, ← sub_self u]
  exact ((h.comp tendsto_fst).sub (h.comp tendsto_snd)).congr fun p => (Completion.coe_sub _ _).symm
theorem w658416 {ι : Type} {l : Filter ι} {t : ι → S} (h : Tendsto t l (𝓝 0)) (c : ℝ) : Tendsto (fun j => c * ‖t j‖ ^ 2) l (𝓝 0) := by
  have := (h.norm.pow 2).const_mul c
  rwa [norm_zero, zero_pow two_ne_zero, mul_zero] at this
theorem w619158 (X : S →L[ℂ] S) {t : ℕ → S} {u : Completion S} (h : Tendsto (fun j => (t j : Completion S)) atTop (𝓝 u)) (e : X.completion u = u) :
    Tendsto (fun j => ((X (t j) : S) : Completion S)) atTop (𝓝 u) := by
  have := (X.completion.continuous.tendsto u).comp h
  rw [e] at this
  exact this.congr fun j => by simp
omit [InnerProductSpace ℂ S] in
theorem w017596 {m : ℕ} {τ : Fin m → ℕ → S} {w : Fin m → S} (h : ∀ k, Tendsto (τ k) atTop (𝓝 (w k))) : Tendsto (fun j => ∑ k, τ k j) atTop (𝓝 (∑ k, w k)) :=
  tendsto_finset_sum _ fun k _ => h k
end alg
variable {n : ℕ} {V : Type} [NormedAddCommGroup V]
theorem mono {U : Set (Fin n → ℂ)} (u : MeasurableSet U) {f g : (Fin n → ℂ) → V} {M : ℝ} (i : IntegrableOn (fun y => ‖g y‖ ^ 2) U) (h : ∀ y ∈ U, ‖f y‖ ≤ M * ‖g y‖) :
    ∫ y in U, ‖f y‖ ^ 2 ≤ M ^ 2 * ∫ y in U, ‖g y‖ ^ 2 := by
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (i.const_mul _) (ae_restrict_of_forall_mem u fun y m =>
    (pow_le_pow_left₀ (norm_nonneg _) (h y m) 2).trans_eq (mul_pow _ _ _))
theorem w591572 {A U : Set (Fin n → ℂ)} (a : IsCompact A) (o : IsOpen U) (s : U ⊆ A) {f w : (Fin n → ℂ) → V} (p : ContinuousOn f A) (q : ContinuousOn w U) {M : ℝ}
    (b : ∀ y ∈ U, ‖w y‖ ≤ M) : IntegrableOn (fun y => ‖f y - w y‖ ^ 2) U := by
  obtain ⟨M', b'⟩ := a.exists_bound_of_continuousOn p
  refine IntegrableOn.of_bound ((measure_mono s).trans_lt a.measure_lt_top) ((((p.mono s).sub q).norm.pow 2).aestronglyMeasurable o.measurableSet) ((M' + M) ^ 2)
    (ae_restrict_of_forall_mem o.measurableSet fun y u => ?_)
  rw [norm_pow, norm_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (b' y (s u)) (b y u))) 2
variable [NormedSpace ℂ V]
theorem v036057 {A U : Set (Fin n → ℂ)} (a : IsCompact A) (o : IsOpen U) (s : A ⊆ U) {χ : (Fin n → ℂ) → ℝ} (c : Continuous χ) (z : ∀ y ∉ A, χ y = 0) {g : ℕ → (Fin n → ℂ) → V}
    (i : ∀ j, IntegrableOn (fun y => ‖g j y‖ ^ 2) U) (l : Tendsto (fun j => ∫ y in U, ‖g j y‖ ^ 2) atTop (𝓝 0)) (C : ℝ) :
    Tendsto (fun j => C * Real.sqrt (∫ y, ‖χ y • g j y‖ ^ 2)) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := a.exists_bound_of_continuousOn c.continuousOn
  have l' := l.const_mul (|M| ^ 2)
  rw [mul_zero] at l'
  have := (squeeze_zero (f := fun j => ∫ y, ‖χ y • g j y‖ ^ 2) (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun j => ?_) l').sqrt.const_mul C
  · rwa [Real.sqrt_zero, mul_zero] at this
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun y u => ?_).symm.trans_le
    (mono o.measurableSet (i j) fun y _ => (norm_smul _ _).trans_le (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
  · rw [z y fun v => u (s v), zero_smul, norm_zero, zero_pow two_ne_zero]
  by_cases u : y ∈ A
  · exact (hM y u).trans (le_abs_self M)
  · rw [z y u, norm_zero]
    exact abs_nonneg M
theorem w062483 (B : V →L[ℂ] V) {f : (Fin n → ℂ) → V} {y : Fin n → ℂ} (p : DifferentiableAt ℝ f y) (z : ∀ᶠ x in 𝓝 y, B (f x) = 0) (v : Fin n → ℂ) : B (fderiv ℝ f y v) = 0 :=
  (DFunLike.congr_fun (((B.restrictScalars ℝ).hasFDerivAt.comp y p.hasFDerivAt).unique ((hasFDerivAt_const (𝕜 := ℝ) (0 : V) y).congr_of_eventuallyEq z)) v :)
end w675311.w776185.v999912
