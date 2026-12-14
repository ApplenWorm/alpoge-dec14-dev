import Mathlib
import P.M00242
import P.M65216
import P.M97677
import P.M41402
import P.M27044
import P.M36336
import P.M81140

namespace v648205.w838313.v821188

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Complex MeasureTheory

open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private theorem w049445 (g : mixedSpace K → ℂ) (hg : Continuous g) (C c : ℝ)
    (hc : 0 < c) (hgd : ∀ z, ‖g z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2)) : Integrable g := by
  have h : Integrable (fun z : mixedSpace K ↦ Real.exp (-c * ‖z‖ ^ 2)) := by
    refine (integrable_fun_norm_addHaar (volume : Measure (mixedSpace K))
      (f := fun y : ℝ ↦ Real.exp (-c * y ^ 2))).2 ?_
    have := integrableOn_rpow_mul_exp_neg_mul_sq hc
      (s := ((Module.finrank ℝ (mixedSpace K) - 1 : ℕ) : ℝ))
      (by have := Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ (mixedSpace K) - 1); linarith)
    refine this.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
    simp [Real.rpow_natCast]
  exact (h.const_mul C).mono' hg.aestronglyMeasurable (ae_of_all _ hgd)

private theorem w291625 (x y : mixedSpace K) : v137121 K x y = v137121 K y x := by
  unfold v137121
  congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm (x.2 _)]

private theorem w037993 (y : mixedSpace K) : v137121 K 0 y = 0 := by
  simp [v137121]

private theorem w039770 {ι : Type*} [Fintype ι] (v : Module.Basis ι ℚ K) :
    Function.Injective fun k : ι → ℤ ↦ ∑ j, (k j : ℚ) • v j := by
  intro k k' h
  have h' : v.equivFun.symm (fun j ↦ (k j : ℚ)) = v.equivFun.symm (fun j ↦ (k' j : ℚ)) := by
    simpa [Module.Basis.equivFun_symm_apply] using h
  funext j
  exact_mod_cast congrFun (v.equivFun.symm.injective h') j

private noncomputable def w622469 {ι : Type*} [Fintype ι] (v : Module.Basis ι ℚ K)
    (S : Set K) (hS : ∀ x, x ∈ S ↔ ∃ k : ι → ℤ, x = ∑ j, (k j : ℚ) • v j) : (ι → ℤ) ≃ S :=
  Equiv.ofBijective (fun k ↦ ⟨∑ j, (k j : ℚ) • v j, (hS _).2 ⟨k, rfl⟩⟩)
    ⟨fun k k' h ↦ w039770 v (congrArg Subtype.val h),
     fun x ↦ by obtain ⟨k, hk⟩ := (hS x).1 x.2; exact ⟨k, Subtype.ext hk.symm⟩⟩

private theorem w799996 {ι : Type*} [Fintype ι] (v : Module.Basis ι ℚ K)
    (S : Set K) (hS : ∀ x, x ∈ S ↔ ∃ k : ι → ℤ, x = ∑ j, (k j : ℚ) • v j) (k : ι → ℤ) :
    ((w622469 v S hS k : S) : K) = ∑ j, (k j : ℚ) • v j := rfl

private theorem w749062 (M : FractionalIdeal (𝓞 K)⁰ K) (hM : M ≠ 0) (x : K) :
    x ∈ (M : Set K) ↔ ∃ k : Module.Free.ChooseBasisIndex ℤ (Units.mk0 M hM) → ℤ,
      x = ∑ j, (k j : ℚ) • basisOfFractionalIdeal K (Units.mk0 M hM) j := by
  rw [← show x ∈ ((Units.mk0 M hM : FractionalIdeal (𝓞 K)⁰ K) : Set K) ↔ x ∈ (M : Set K) from
    Iff.rfl, ← mem_span_basisOfFractionalIdeal, Submodule.mem_span_range_iff_exists_fun]
  simp_rw [← Int.cast_smul_eq_zsmul ℚ]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩

private theorem w952962 {ι : Type*} [Fintype ι] (v : ι → K) (k : ι → ℤ) :
    mixedEmbedding K (∑ j, (k j : ℚ) • v j) = ∑ j, (k j : ℝ) • mixedEmbedding K (v j) := by
  simp only [map_sum, Int.cast_smul_eq_zsmul, map_zsmul]

private theorem w251201 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Module.Basis ι ℚ K) (i : ι) (k : ι → ℤ) :
    Algebra.trace ℚ K (v i * ∑ j, (k j : ℚ) • v.traceDual j) = k i := by
  simp [Finset.mul_sum, mul_smul_comm, map_sum, Module.Basis.trace_mul_traceDual]

private noncomputable def w561687 {ι : Type*} [Fintype ι] (w : ι → mixedSpace K) :
    (ι → ℝ) →ₗ[ℝ] mixedSpace K where
  toFun t := ∑ j, t j • w j
  map_add' s t := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a t := by simp [Finset.smul_sum, smul_smul]

private theorem w127030 {ι : Type*} [Fintype ι] (w : ι → mixedSpace K) (t : ι → ℝ) :
    w561687 w t = ∑ j, t j • w j := rfl

theorem w375349 (M : FractionalIdeal (𝓞 K)⁰ K) (hM : M ≠ 0)
    (g : mixedSpace K → ℂ) (hg : Continuous g) (C c : ℝ) (hc : 0 < c)
    (hgd : ∀ z, ‖g z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2))
    (w121581 : ∀ z, ‖w099316 K g z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2)) (r : K) :
    (Summable fun m : (M : Set K) ↦ g (mixedEmbedding K (r + m))) ∧
    (Summable fun b : v648205.w838313.v394382 (M : Set K) ↦ w099316 K g (mixedEmbedding K b)) ∧
    ∑' m : (M : Set K), g (mixedEmbedding K (r + m)) =
      ((ZLattice.covolume (mixedEmbedding.idealLattice K (Units.mk0 M hM)) : ℝ) : ℂ)⁻¹ *
        ∑' b : v648205.w838313.v394382 (M : Set K), w099316 K g (mixedEmbedding K b) *
          exp (((2 * Real.pi * ((Algebra.trace ℚ K (r * b) : ℚ) : ℝ) : ℝ) : ℂ) * I) := by
  set J : (FractionalIdeal (𝓞 K)⁰ K)ˣ := Units.mk0 M hM with w513829
  set w892533 := basisOfFractionalIdeal K J with w791419
  set e := fractionalIdealLatticeBasis K J with he
  set cd := w892533.traceDual with hcd
  have w681963 : ∀ i, e i = mixedEmbedding K (w892533 i) := fun i ↦ fractionalIdealLatticeBasis_apply K J i
  set w351321 := w622469 w892533 (M : Set K) (w749062 M hM) with w337753
  set w158654 := w622469 cd (v648205.w838313.v394382 (M : Set K)) (w479714 M hM)
    with w412077
  set β : (Module.Free.ChooseBasisIndex ℤ J → ℤ) → mixedSpace K :=
    fun k ↦ mixedEmbedding K (∑ j, (k j : ℚ) • cd j) with w499597
  set ψ := w561687 (fun j ↦ mixedEmbedding K (cd j)) with w712321
  have w936800 : ∀ k, ψ (fun i ↦ (k i : ℝ)) = β k := by
    intro k
    simp only [w712321, w127030, w499597, w952962]
  have w313463 : ∀ t i, v137121 K (ψ t) (e i) = t i := by
    intro t i
    have h := w142223 (K := K) 0 (e i) t (fun j ↦ mixedEmbedding K (cd j))
    rw [zero_add, w037993, zero_add] at h
    rw [w712321, w127030, h]
    simp only [w681963, w220426, hcd, Module.Basis.trace_traceDual_mul]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Ne.symm hj])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    simp
  have w680781 : Function.Injective ψ := by
    intro t t' h
    funext i
    rw [← w313463 t i, ← w313463 t' i, h]
  have w326949 : ∀ k i, v137121 K (e i) (β k) = k i := by
    intro k i
    rw [w681963, w499597, w220426, hcd, w251201]
    simp
  have hgi : Integrable g := w049445 g hg C c hc hgd
  set F : (Module.Free.ChooseBasisIndex ℤ J → ℝ) → ℂ :=
    fun t ↦ g (mixedEmbedding K r + ∑ i, t i • e i) with w517647
  have hFc : Continuous F :=
    hg.comp (continuous_const.add (continuous_finsetSum _ fun i _ ↦
      (continuous_apply i).smul continuous_const))
  obtain ⟨C', hC'⟩ := w982998 e.equivFun.symm.toLinearMap
    e.equivFun.symm.injective C c hc (mixedEmbedding K r) g hgd
  have w807590 : ∀ t, ‖F t‖ ≤ C' * ∏ i, ((1 + |t i|) ^ 2)⁻¹ := by
    intro t
    simpa [w517647, Module.Basis.equivFun_symm_apply] using hC' t
  have hsF : Summable fun k : Module.Free.ChooseBasisIndex ℤ J → ℤ ↦ ‖F (fun i ↦ (k i : ℝ))‖ := by
    have := w577713 e.equivFun.symm.toLinearMap
      e.equivFun.symm.injective C c hc (mixedEmbedding K r) g hgd
    simpa [w517647, Module.Basis.equivFun_symm_apply] using this
  have w168988 : Summable fun k : Module.Free.ChooseBasisIndex ℤ J → ℤ ↦ ‖w099316 K g (β k)‖ := by
    have := w577713 ψ w680781 C c hc 0 (w099316 K g) w121581
    simp only [zero_add, w936800] at this
    exact this
  set w907786 : ℝ := (volume (ZSpan.fundamentalDomain e)).toReal with w801122
  have hint : ∀ n : Module.Free.ChooseBasisIndex ℤ J → ℤ,
      ∫ u, F u * exp (-((2 * Real.pi * ∑ i, (n i : ℝ) * u i : ℝ) : ℂ) * I) =
        (w907786 : ℂ)⁻¹ * exp (((2 * Real.pi * v137121 K (mixedEmbedding K r) (β n) : ℝ) : ℂ) * I) *
          w099316 K g (β n) := by
    intro n
    exact w703416 e g hgi (mixedEmbedding K r) (β n) n (w326949 n)
  have hs : Summable fun n : Module.Free.ChooseBasisIndex ℤ J → ℤ ↦
      ∫ u, F u * exp (-((2 * Real.pi * ∑ i, (n i : ℝ) * u i : ℝ) : ℂ) * I) := by
    simp_rw [hint]
    refine Summable.of_norm_bounded (w168988.mul_left ‖(w907786 : ℂ)⁻¹‖) fun n ↦ ?_
    rw [norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one]
  have hP := w447954 F hFc C' w807590 hs 0
  simp only [zero_add, Pi.zero_apply, mul_zero, Finset.sum_const_zero, ofReal_zero, zero_mul,
    Complex.exp_zero, mul_one] at hP
  have w612022 : ∀ k, g (mixedEmbedding K (r + (w351321 k : K))) = F (fun i ↦ (k i : ℝ)) := by
    intro k
    rw [w337753, w799996, map_add, w952962, w517647]
    simp only [w681963]
  have hvol : w907786 = ZLattice.covolume (mixedEmbedding.idealLattice K J) := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _ (fundamentalDomain_idealLattice K J),
      measureReal_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [← w351321.summable_iff]
    refine Summable.of_norm ?_
    simpa only [Function.comp_apply, w612022] using hsF
  · rw [← w158654.summable_iff]
    refine Summable.of_norm ?_
    simpa only [Function.comp_apply, w412077, w799996, w499597] using w168988
  · rw [← w351321.tsum_eq, ← w158654.tsum_eq]
    simp only [w612022]
    rw [hP, ← hvol, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [hint]
    simp only [w499597, w220426]
    rw [mul_assoc, mul_comm (cexp _)]
    rfl

end v648205.w838313.v821188
