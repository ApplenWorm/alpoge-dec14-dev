import Mathlib
set_option autoImplicit false

namespace w438756.w351078
open NumberField Module
variable {K F E Ω : Type} [Field K] [Field F] [Field E] [Field Ω] [NumberField K] [NumberField F] [NumberField E]

theorem w780968 [IsAlgClosed Ω] [CharZero Ω] {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ F) (σ τ : F →ₐ[ℚ] Ω) [Decidable (σ = τ)] :
    ∑ i, τ (b.traceDual i) * σ (b i) = if σ = τ then 1 else 0 := by
  classical
  have := Fintype.linearIndependent_iffₛ.1 (linearIndependent_algHom_toLinearMap ℚ F Ω) (fun σ => ∑ i, τ (b.traceDual i) * σ (b i))
    (fun σ => if σ = τ then 1 else 0) (LinearMap.ext fun y => by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply, smul_eq_mul, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
      rw [Finset.sum_comm]
      conv_rhs => rw [← b.traceDual.sum_repr y, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, map_mul, AlgHom.commutes, b.traceDual_repr_apply, Algebra.traceForm_apply, trace_eq_sum_embeddings, Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ => by rw [map_mul]; ring) σ
  convert this

theorem v891008 [Algebra K E] (f : F →+* E) (h : Submodule.span K (Set.range f) = ⊤) {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ F)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] [Algebra E Ω] [Algebra K Ω] [IsScalarTower K E Ω] (x : E) :
    ∑ i, f (b.traceDual i) * algebraMap K E (Algebra.trace K E (x * f (b i))) = x := by
  classical
  apply (algebraMap E Ω).injective
  simp only [map_sum, map_mul, ← IsScalarTower.algebraMap_apply, trace_eq_sum_embeddings, Finset.mul_sum]
  have e : ∀ s : E →ₐ[K] Ω, ∑ i, algebraMap E Ω (f (b.traceDual i)) * (s x * s (f (b i))) =
      if s = IsScalarTower.toAlgHom K E Ω then s x else 0 := fun s => by
    have c := w780968 b (s.toRingHom.comp f).toRatAlgHom ((algebraMap E Ω).comp f).toRatAlgHom
    have c : ∑ i, algebraMap E Ω (f (b.traceDual i)) * s (f (b i)) = _ := c
    simp only [mul_left_comm _ (s x), ← Finset.mul_sum, c]
    by_cases q : s = IsScalarTower.toAlgHom K E Ω
    · rw [if_pos q, if_pos (by rw [q]; rfl), mul_one]
    · rw [if_neg q, if_neg fun z => q (AlgHom.toLinearMap_injective (LinearMap.ext_on_range h fun a => AlgHom.congr_fun z a)), mul_zero]
  rw [Finset.sum_comm]
  simp [e]

theorem w189206 (i : Free.ChooseBasisIndex ℤ (𝓞 F)) : IsIntegral ℤ ((discr F : F) * (integralBasis F).traceDual i) := by
  have m : (discr F : F) ∈ IsLocalization.coeSubmodule F (differentIdeal ℤ (𝓞 F)) :=
    (IsLocalization.mem_coeSubmodule _ _).2 ⟨_, discr_mem_differentIdeal F (𝓞 F), map_intCast _ _⟩
  rw [coeSubmodule_differentIdeal ℤ ℚ, Submodule.mem_div_iff_forall_mul_mem] at m
  obtain ⟨y, e⟩ := Submodule.mem_one.1 (m ((integralBasis F).traceDual i) (Submodule.mem_traceDual.2 fun a ha => by
    obtain ⟨a, rfl⟩ := Submodule.mem_one.1 ha
    refine ⟨_, (integralBasis_repr_apply F a i).symm.trans ?_⟩
    conv_lhs => rw [← (integralBasis F).traceDual_traceDual]
    rw [Basis.traceDual_repr_apply, Algebra.traceForm_apply, Algebra.traceForm_apply, mul_comm]))
  exact e ▸ y.2

theorem w930466 [Algebra K E] (f : F →+* E) (h : Submodule.span K (Set.range f) = ⊤) : (discr F : 𝓞 E) ∈ differentIdeal (𝓞 K) (𝓞 E) := by
  have m : (discr F : E) ∈ IsLocalization.coeSubmodule E (differentIdeal (𝓞 K) (𝓞 E)) := by
    rw [coeSubmodule_differentIdeal (𝓞 K) K, Submodule.mem_div_iff_forall_mul_mem]
    intro x u
    have i : ∀ j, IsIntegral ℤ (f (integralBasis F j)) := fun j => map_isIntegral_int f (by
      rw [integralBasis_apply]; exact (RingOfIntegers.basis F j).2)
    have t : ∀ j, IsIntegral ℤ (Algebra.trace K E (x * f (integralBasis F j))) := fun j =>
      let ⟨y, e⟩ := Submodule.mem_traceDual.1 u _ (Submodule.mem_one.2 ⟨⟨_, i j⟩, rfl⟩); (show (y : K) = _ from e) ▸ y.2
    refine Submodule.mem_one.2 ⟨⟨_, show IsIntegral ℤ ((discr F : E) * x) from ?_⟩, rfl⟩
    rw [← v891008 f h (integralBasis F) (AlgebraicClosure E) x, Finset.mul_sum]
    refine IsIntegral.sum _ fun j _ => ?_
    rw [← mul_assoc]
    exact IsIntegral.mul (by simpa using map_isIntegral_int f (w189206 j)) (t j).algebraMap
  obtain ⟨y, a, e⟩ := (IsLocalization.mem_coeSubmodule _ _).1 m
  rwa [show (discr F : 𝓞 E) = y from RingOfIntegers.coe_injective ((map_intCast _ _).trans e.symm)]

theorem w195137 [Algebra K E] (f : F →+* E) (h : Submodule.span K (Set.range f) = ⊤) : finrank ℚ E ≤ finrank ℚ K * finrank ℚ F ∧
    Real.log |(discr E : ℝ)| ≤ finrank ℚ E * Real.log |(discr F : ℝ)| + finrank ℚ F * Real.log |(discr K : ℝ)| := by
  have sp : Submodule.span K (Set.range (f ∘ finBasis ℚ F)) = ⊤ := top_unique (h.ge.trans (Submodule.span_le.2 (by
    rintro _ ⟨x, rfl⟩
    rw [Set.range_comp]
    exact Submodule.span_le_restrictScalars ℚ K _ (Submodule.apply_mem_span_image_of_mem_span f.toRatAlgHom.toLinearMap
      ((finBasis ℚ F).mem_span x)))))
  have r : finrank K E ≤ finrank ℚ F := (finrank_le_of_span_eq_top sp).trans_eq (Fintype.card_fin _)
  refine ⟨(finrank_mul_finrank ℚ K E).ge.trans (Nat.mul_le_mul_left _ r), ?_⟩
  have p : ∀ (K : Type) [Field K] [NumberField K], 0 < (discr K).natAbs := fun K _ _ => Int.natAbs_pos.2 (discr_ne_zero K)
  have N := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 (w930466 f h))
  rw [Ideal.absNorm_span_singleton, ← eq_intCast (algebraMap ℤ (𝓞 E)), Algebra.norm_algebraMap, RingOfIntegers.rank, Int.natAbs_pow] at N
  have D := (natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) E (𝓞 E)).trans_le
    (Nat.mul_le_mul (Nat.le_of_dvd (pow_pos (p F) _) N) (Nat.pow_le_pow_right (p K) r))
  simp only [← Int.cast_abs, ← Nat.cast_natAbs]
  rw [← Real.log_pow, ← Real.log_pow, ← Real.log_mul (pow_pos (Nat.cast_pos.2 (p F)) _).ne' (pow_pos (Nat.cast_pos.2 (p K)) _).ne']
  exact Real.log_le_log (Nat.cast_pos.2 (p E)) (by exact_mod_cast D)

theorem v957874 {a k e g : ℕ} {x y z Δ : ℝ} (h1 : e ≤ k * a) (h2 : z ≤ e * x + a * y) (d : a ≤ g) (l : x ≤ g) (w253539 : 0 ≤ y) (h : k + y ≤ Δ) :
    e + z ≤ (g * g + g : ℕ) * Δ := by
  have e1 : (e : ℝ) ≤ k * g := by exact_mod_cast h1.trans (Nat.mul_le_mul_left _ d)
  have d1 : (a : ℝ) ≤ g := Nat.cast_le.2 d
  have w586492 : (0 : ℝ) ≤ g := g.cast_nonneg
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left l e.cast_nonneg, mul_le_mul_of_nonneg_right e1 w586492, mul_le_mul_of_nonneg_right d1 w253539,
    mul_nonneg (mul_nonneg w586492 w586492) w253539]
end w438756.w351078
