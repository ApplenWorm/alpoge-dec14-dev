module
public import P.M67458
public import P.M52950

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

private theorem w752089 (t : ℝ) : 2 * Real.posLog t = Real.log t + |Real.log t| := by
  rw [← Real.half_mul_log_add_log_abs]
  ring

private theorem w320726 {K : Type} [Field K] [NumberField K] {y : K} (hy : y ≠ 0)
    (s : Finset (FinitePlace K)) (hs : (Function.mulSupport fun v : FinitePlace K => v y) ⊆ s) :
    ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w y) + ∑ v ∈ s, Real.log (v y) = 0 := by
  have hpf := NumberField.prod_abs_eq_one hy
  rw [finprod_eq_prod_of_mulSupport_subset _ hs] at hpf
  have hinf : ∀ w ∈ (Finset.univ : Finset (InfinitePlace K)), w y ^ w.mult ≠ 0 :=
    fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr hy).ne'
  have hfin : ∀ v ∈ s, v y ≠ 0 := fun v _ => (FinitePlace.pos_iff.mpr hy).ne'
  have h := congrArg Real.log hpf
  rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr hinf) (Finset.prod_ne_zero_iff.mpr hfin),
    Real.log_prod hinf, Real.log_prod hfin, Real.log_one] at h
  simpa only [Real.log_pow] using h

theorem w648385 : w637014 := by
  intro K _ _ y hy
  have hd : (Module.finrank ℚ K : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  have e : 2 * (Module.finrank ℚ K : ℝ) * w321066 y = 2 * Height.logHeight₁ y := by
    rw [w070094.1 K y]
    field_simp
  have hs : (Function.mulSupport fun v : FinitePlace K => v y).Finite :=
    FinitePlace.hasFiniteMulSupport hy
  have hsub : ∀ f : ℝ → ℝ, f 1 = 0 →
      (Function.support fun v : FinitePlace K => f (v y)) ⊆ hs.toFinset := by
    intro f hf v w573381
    rw [hs.coe_toFinset, Function.mem_mulSupport]
    intro h1
    apply w573381
    simp only at h1 ⊢
    rw [h1, hf]
  have w463900 := w320726 hy hs.toFinset hs.coe_toFinset.ge
  rw [e, NumberField.logHeight₁_eq,
    finsum_eq_sum_of_support_subset _ (hsub Real.posLog Real.posLog_one),
    finsum_eq_sum_of_support_subset _ (hsub (fun t => |Real.log t|) (by simp))]
  calc 2 * (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w y) +
        ∑ v ∈ hs.toFinset, Real.posLog (v y))
      = ∑ w : InfinitePlace K, (w.mult : ℝ) * (2 * Real.posLog (w y)) +
        ∑ v ∈ hs.toFinset, 2 * Real.posLog (v y) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ w : InfinitePlace K, (w.mult : ℝ) * (Real.log (w y) + |Real.log (w y)|) +
        ∑ v ∈ hs.toFinset, (Real.log (v y) + |Real.log (v y)|) := by
        simp only [w752089]
    _ = (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w y) +
          ∑ v ∈ hs.toFinset, Real.log (v y)) +
        (∑ w : InfinitePlace K, (w.mult : ℝ) * |Real.log (w y)| +
          ∑ v ∈ hs.toFinset, |Real.log (v y)|) := by
        simp only [mul_add, Finset.sum_add_distrib]
        ring
    _ = _ := by rw [w463900, zero_add]

end w439130.v447140.v804606
