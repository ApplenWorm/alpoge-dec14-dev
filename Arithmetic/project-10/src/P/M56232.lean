module
public import P.M26446

@[expose] public section

namespace w387988

open w351061 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace w014623

theorem w491268 (σ : SL(2, ℤ)) (τ : ℍ) :
    ((σ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((σ 1 1 : ℤ) : ℂ) ≠ 0 := by
  intro h
  have w588651 := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, coe_im,
    coe_re, zero_mul, add_zero] at w588651
  have hc : σ 1 0 = 0 := by
    have := mul_eq_zero.mp w588651
    rcases this with hc | hc
    · exact_mod_cast hc
    · exact absurd hc τ.im_pos.ne'
  have hd : σ 1 1 = 0 := by
    rw [hc] at h
    simpa using h
  have w557112 := Matrix.SpecialLinearGroup.det_coe σ
  rw [Matrix.det_fin_two, hc, hd] at w557112
  simp at w557112

end w014623

open w014623 in
theorem w747067 : w014623 := by
  intro w m k γ P hP hinj hrel
  have hN : (⋃ j, (fun τ : ℍ => γ j • τ) ⁻¹' {τ : ℍ | ∑ i, P i τ * w τ ^ (i : ℕ) ≠ 0}).Countable :=
    Set.countable_iUnion fun j => hrel.preimage (MulAction.injective (γ j))
  have hsub : {τ : ℍ | Function.Injective fun i => w (γ i • τ)} \
      (⋃ j, (fun τ : ℍ => γ j • τ) ⁻¹' {τ : ℍ | ∑ i, P i τ * w τ ^ (i : ℕ) ≠ 0}) ⊆
      {τ : ℍ | ∀ i, P i τ = 0} := by
    rintro τ ⟨w336141, w747488⟩
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq, not_exists, not_not] at w747488
    have w573381 : (fun i => P i τ) = 0 := by
      refine Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero w336141 fun j => ?_
      have h0 := w747488 j
      simp only [hP _ (γ j) τ, mul_assoc, ← Finset.mul_sum] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (w491268 _ _))
    exact fun i => congrFun w573381 i
  intro w512847
  exact hinj (((w512847.mono hsub).union hN).mono (Set.subset_sdiff_union _ _))

end w387988
