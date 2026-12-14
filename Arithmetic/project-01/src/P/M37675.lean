import Mathlib

open MvPolynomial Topology Filter

namespace w675311.w874813

theorem v532100 {ι : Type} (x y : ι → ℂ) {Δ : MvPolynomial ι ℂ} (h : eval x Δ ≠ 0) : {s : ℂ | eval (x + s • (y - x)) Δ = 0}.Finite := by
  have e : ∀ s : ℂ, (aeval (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i - x i)) Δ).eval s =
      eval (x + s • (y - x)) Δ := fun s => by
    clear h
    induction Δ using MvPolynomial.induction_on with
    | C a => simp
    | add p q a b => simp only [map_add, Polynomial.eval_add, a, b]
    | mul_X p j a =>
      simp only [map_mul, Polynomial.eval_mul, a]
      simp
  simp only [← e]
  refine Polynomial.finite_setOfPred_isRoot fun z => h ?_
  have := (e 0).symm
  rwa [z, zero_smul, add_zero, Polynomial.eval_zero] at this

theorem w754461 {ι : Type} {V : Set (ι → ℂ)} (o : IsOpen V) (c : Convex ℝ V) (Δ : MvPolynomial ι ℂ) :
    IsPreconnected {w ∈ V | eval w Δ ≠ 0} := by
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  have k : Continuous fun p : ℝ × ℝ => x + ((p.2 : ℂ) + (p.1 * (p.2 * (1 - p.2)) : ℝ) * Complex.I) • (y - x) := by fun_prop
  have ev := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun t s => x + ((s : ℂ) + (t * (s * (1 - s)) : ℝ) * Complex.I) • (y - x) ∈ V) fun s m =>
      k.continuousAt.eventually_mem (o.mem_nhds (by simpa using c.add_smul_sub_mem hx.1 hy.1 m))
  obtain ⟨t, ht, w408590⟩ := (infinite_of_mem_nhds (0 : ℝ) ev).exists_notMem_finite
    ((v532100 x y hx.2).image fun z => z.im / (z.re * (1 - z.re)))
  refine ⟨(fun s : ℝ => x + ((s : ℂ) + (t * (s * (1 - s)) : ℝ) * Complex.I) • (y - x)) '' Set.Icc 0 1, ?_, ⟨0, by simp, by simp⟩,
    ⟨1, by simp, by simp⟩, isPreconnected_Icc.image _ (k.comp (Continuous.prodMk_right t)).continuousOn⟩
  rintro _ ⟨s, m, rfl⟩
  refine ⟨ht s m, fun z => ?_⟩
  by_cases s0 : s = 0
  · exact hx.2 (by simpa [s0] using z)
  by_cases s1 : s = 1
  · exact hy.2 (by simpa [s1] using z)
  refine w408590 ⟨_, z, ?_⟩
  simp only [Complex.add_im, Complex.add_re, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_I_im, Complex.mul_I_re, neg_zero, add_zero, zero_add]
  exact mul_div_cancel_right₀ _ (mul_ne_zero s0 (sub_ne_zero.2 (Ne.symm s1)))

variable {k : Type} [Field k] [Algebra k ℂ]

theorem v749107 {A : Type} [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] {g : A} (h : g ≠ 0) :
    ∃ φ : A →ₐ[k] ℂ, φ g ≠ 0 := by
  have j : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  obtain ⟨M, ⟨-, m⟩, n⟩ := Ideal.eq_jacobson_iff_notMem.1 (j.out (Ideal.isRadical_bot (R := A))) g h
  let _ := Ideal.Quotient.field M
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ M)
  exact ⟨(IsAlgClosed.lift : (A ⧸ M) →ₐ[k] ℂ).comp (Ideal.Quotient.mkₐ k M),
    (map_ne_zero (IsAlgClosed.lift : (A ⧸ M) →ₐ[k] ℂ)).2 (mt Ideal.Quotient.eq_zero_iff_mem.1 n)⟩

theorem w236555 {ι : Type} [Fintype ι] {Δ : MvPolynomial ι k} (h : Δ ≠ 0) (w : ι → ℂ) : ∃ᶠ w' in 𝓝 w, aeval w' Δ ≠ 0 := fun e =>
  h (map_injective _ (algebraMap k ℂ).injective (MvPolynomial.funext fun x => by
    have := (AnalyticOnNhd.eval_mvPolynomial (map (algebraMap k ℂ) Δ)).eq_of_eventuallyEq (analyticOnNhd_const (v := 0))
      (e.mono fun y q => by simpa [aeval_def] using q)
    simpa using congrFun this x))

omit [Algebra k ℂ] in
theorem v375454 {E ι : Type} [Field E] [Algebra k E] {A : Subalgebra k E} {τ : ι → A} (b : IsTranscendenceBasis k fun i => (τ i : E))
    {g : A} (h : g ≠ 0) : ∃ Δ : MvPolynomial ι k, Δ ≠ 0 ∧ g ∣ aeval τ Δ := by
  obtain ⟨t, m, ⟨r, hr⟩, w575353, e⟩ := (b.isAlgebraic.isAlgebraic (g : E)).exists_nonzero_eq_adjoin_mul
    (mem_nonZeroDivisors_of_ne_zero fun z => h (Subtype.ext z))
  have le : Algebra.adjoin k (Set.range fun i => (τ i : E)) ≤ A := Algebra.adjoin_le (Set.range_subset_iff.2 fun i => (τ i).2)
  have w563421 : t ∈ A := by
    clear e
    induction m using Algebra.adjoin_induction with
    | mem x q => exact q ▸ g.2
    | algebraMap r => exact le r.2
    | add x y _ _ a b => exact add_mem a b
    | mul x y _ _ a b => exact mul_mem a b
  obtain ⟨Δ, rfl⟩ := (Algebra.adjoin_range_eq_range_aeval k _).le hr
  exact ⟨Δ, fun z => w575353 (Subtype.ext (by simp [z])), ⟨t, w563421⟩, Subtype.ext ((comp_aeval_apply τ A.val Δ).trans e.symm)⟩

end w675311.w874813
