import P.M35784
import P.M95314

noncomputable section
namespace w439130.w906888.w487073
open NumberField Module w439130.v896959
open scoped nonZeroDivisors

namespace w391917

variable {F : Type} [Field F] [NumberField F]

theorem w253319 (x : F) (B : ℝ) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun φ : F →+* ℂ => ‖φ x‖₊)
  rw [house_eq_sup', hφ, coe_nnnorm, ← InfinitePlace.apply]
  exact h _

theorem w904142 : 0 ≤ w836812 F :=
  div_nonneg w439130.v810589.w740735.w441119 (Nat.cast_nonneg _)

theorem w078925 : Real.log (w640820 F) ≤ 2 * w697787 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have hL := w904142 (F := F)
  have hl := Real.log_nonneg hd
  have h2 := Real.log_two_lt_d9
  rw [w640820, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity),
    Real.log_exp, Real.log_pow, w697787]
  push_cast
  nlinarith

theorem w643381 : 2 ≤ w640820 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have he : 1 ≤ Real.exp (w836812 F) := Real.one_le_exp w904142
  have w469865 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
  rw [w640820]
  nlinarith

end w391917

open w439130.v810589.w740735 w391917 in
theorem w197134 : w391917 := by
  intro w146159 F _ _ n A hA hfin hn
  classical
  have w143865 : ∀ w, 0 ≤ n w := fun w => (hn w).elim (fun h => h.ge)
      (fun h => (w841836 w).le.trans h)
  set T := hfin.toFinset with hT
  have hsum : ∑ᶠ w, n w = ∑ w ∈ T, n w := finsum_eq_sum _ hfin
  have w022392 : 0 ≤ ∑ᶠ w, n w := finsum_nonneg w143865
  have w110546 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have hd : (0 : ℝ) < finrank ℚ F := by linarith
  have hE : 0 ≤ w697787 F :=
    add_nonneg (by linarith [Real.log_nonneg w110546]) (w904142 (F := F))
  have hrhs : 0 ≤ 3 * (∑ᶠ w, n w) / finrank ℚ F := div_nonneg (by linarith) hd.le
  by_cases w706548 : T = ∅
  · refine ⟨1, ∅, one_ne_zero, ?_, by simp, ?_, ?_⟩
    · have h1 : w168457 (1 : 𝓞 F) = 0 := by
        rw [w168457, max_eq_left (w253319 _ _ fun w => by simp), Real.log_one]
      rw [h1]
      linarith
    · intro w _
      left
      by_contra h
      have hw : w ∈ T := hfin.mem_toFinset.mpr h
      rw [w706548] at hw
      exact absurd hw (Finset.notMem_empty w)
    · rw [Finset.sum_empty]
      exact div_nonneg (by linarith) (Nat.cast_nonneg _)
  set k : FinitePlace F → ℕ := fun w =>
    ⌈n w / (A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))⌉₊ with hk
  choose a ha ha' using fun w => w017931 w (k w)
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := T)
      (fun w => w.maximalIdeal.asIdeal)
    (fun w => k w + 1) (fun w _ => w.maximalIdeal.prime)
    (fun i _ j _ hij h => hij (FinitePlace.maximalIdeal_injective
        (IsDedekindDomain.HeightOneSpectrum.ext h)))
    (fun w => a w)
  set J : Ideal (𝓞 F) := ∏ w ∈ T, w.maximalIdeal.asIdeal ^ (k w + 1) with w513829
  have w632629 : J ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]
    exact Finset.prod_ne_zero_iff.mpr fun w _ =>
        pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact w.maximalIdeal.ne_bot)
  have w815212 : ∀ w ∈ T, J ≤ w.maximalIdeal.asIdeal ^ (k w + 1) := fun w hw =>
    Ideal.le_of_dvd (Finset.dvd_prod_of_mem (fun v => v.maximalIdeal.asIdeal ^ (k v + 1)) hw)
  have hx1 : (1 : ℝ) ≤ (Ideal.absNorm J : ℝ) := by
    have : Ideal.absNorm J ≠ 0 := fun h => w632629 (Ideal.absNorm_eq_zero_iff.mp h)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  set N₀ : ℝ := (Ideal.absNorm J : ℝ) ^ ((finrank ℚ F : ℝ)⁻¹) with hN₀
  have w882835 : 1 ≤ N₀ := Real.one_le_rpow hx1 (inv_nonneg.mpr hd.le)
  have w728137 : ∏ w : InfinitePlace F, N₀ ^ w.mult = (Ideal.absNorm J : ℝ) := by
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
      Real.rpow_inv_natCast_pow (by linarith) finrank_pos.ne']
  have w588781 : (J : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := (FractionalIdeal.coeIdeal_ne_zero).mpr w632629
  obtain ⟨u', hu', w005232⟩ := w146159 F (J : FractionalIdeal (𝓞 F)⁰ F) (fun _ => N₀) w588781
      (fun _ => by linarith)
    (by rw [FractionalIdeal.coeIdeal_absNorm, w728137, Rat.cast_natCast]) (mixedEmbedding F (y : F))
  obtain ⟨j, hj, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hu'
  set z : 𝓞 F := y - j with hz
  have hzw : ∀ w ∈ T, z ∈ w.maximalIdeal.asIdeal ^ k w ∧
      z ∉ w.maximalIdeal.asIdeal ^ (k w + 1) := by
    intro w hw
    have hy' := w671287 _ _ (ha w) (ha' w) (hy w hw)
    apply w671287 _ _ hy'.1 hy'.2
    have hzy : z - y = -j := by rw [hz]; ring
    rw [hzy]
    exact neg_mem (w815212 w hw hj)
  have w110577 : ∀ w : InfinitePlace F, w (z : F) ≤ w640820 F * N₀ := by
    intro w
    have h := w005232 w
    have e : ((z : 𝓞 F) : F) = (y : F) - algebraMap (𝓞 F) F j := by rw [hz]; push_cast; rfl
    rwa [← map_sub, mixedEmbedding.normAtPlace_apply, ← e] at h
  obtain ⟨w₀, hw₀⟩ := Finset.nonempty_iff_ne_empty.mpr w706548
  have w333658 : z ≠ 0 := by
    intro h0
    exact (hzw w₀ hw₀).2 (h0 ▸ Ideal.zero_mem _)
  have w107972 : ∀ w ∈ T, w (z : F) = ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ k w)⁻¹ :=
    fun w hw => w297289 w z _ (hzw w hw).1 (hzw w hw).2
  have w463900 : ∀ w ∈ T, -Real.log (w (z : F)) =
      k w * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
    intro w hw
    rw [w107972 w hw, Real.log_inv, Real.log_pow, neg_neg]
  have hpos : ∀ w ∈ T, 0 < n w := fun w hw =>
    lt_of_le_of_ne (w143865 w) (Ne.symm (hfin.mem_toFinset.mp hw))
  have w619423 : ∀ w ∈ T, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w := fun w hw =>
    (hn w).resolve_left (hpos w hw).ne'
  have hb := fun w (hw : w ∈ T) => w474772 hA (hpos w hw) (w841836 w)
  have w578897 : ∀ w ∈ T, 1 ≤ k w := fun w hw =>
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos (hpos w hw) (by
      have := w841836 w
      have : (0 : ℝ) < A := by exact_mod_cast hA
      positivity))).ne'
  refine ⟨z, T.filter fun w => 2 ≤ k w, w333658, ?_, ?_, ?_, ?_⟩
  · have w946225 : Real.log (Ideal.absNorm J : ℝ) ≤ 3 * ∑ᶠ w, n w := by
      rw [w513829, map_prod]
      simp_rw [map_pow]
      rw [Nat.cast_prod, Real.log_prod (fun w _ => by
        have := w411799 w
        exact_mod_cast pow_ne_zero _ (by omega : Ideal.absNorm w.maximalIdeal.asIdeal ≠ 0)), hsum,
            Finset.mul_sum]
      apply Finset.sum_le_sum
      intro w hw
      rw [Nat.cast_pow, Real.log_pow]
      push_cast
      exact (hb w hw).2.1 (w619423 w hw)
    have hμ := w643381 (F := F)
    have hlh : w168457 z ≤ Real.log (w640820 F) + Real.log N₀ := by
      rw [w168457, ← Real.log_mul (by linarith) (by linarith)]
      exact Real.log_le_log (by positivity)
          (max_le (by nlinarith) (w253319 _ _ w110577))
    have hN : Real.log N₀ ≤ 3 * (∑ᶠ w, n w) / finrank ℚ F := by
      rw [hN₀, Real.log_rpow (by linarith), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right w946225 hd.le
    linarith [w078925 (F := F)]
  · intro w hw
    obtain ⟨w738511, w053627⟩ := Finset.mem_filter.mp hw
    refine ⟨?_, ?_⟩
    · rw [w107972 w w738511]
      apply inv_lt_one_of_one_lt₀
      apply one_lt_pow₀ _ (by omega)
      have := w411799 w
      exact_mod_cast (show 1 < Ideal.absNorm w.maximalIdeal.asIdeal by omega)
    · rw [w463900 w w738511]
      exact (hb w w738511).1
  · intro w hw
    by_cases w738511 : w ∈ T
    · right
      have w053627 : k w = 1 := by
        have := w578897 w w738511
        by_contra h
        exact hw (Finset.mem_filter.mpr ⟨w738511, by omega⟩)
      refine ⟨by rw [w107972 w w738511, w053627, pow_one], ?_⟩
      have := (hb w w738511).1
      rw [show ⌈n w / (A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))⌉₊ = 1 from w053627] at this
      simpa using this
    · left
      by_contra h
      exact w738511 (hfin.mem_toFinset.mpr h)
  · calc ∑ w ∈ T.filter (fun w => 2 ≤ k w), -Real.log (w (z : F))
        ≤ ∑ w ∈ T.filter (fun w => 2 ≤ k w), 2 * n w / A := by
          apply Finset.sum_le_sum
          intro w hw
          obtain ⟨w738511, w053627⟩ := Finset.mem_filter.mp hw
          rw [w463900 w w738511]
          exact (hb w w738511).2.2 w053627
      _ ≤ ∑ w ∈ T, 2 * n w / A :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun w _ _ => div_nonneg (by linarith [w143865 w]) (Nat.cast_nonneg _))
      _ = 2 * (∑ᶠ w, n w) / A := by
          rw [hsum, Finset.mul_sum, Finset.sum_div]

end w439130.w906888.w487073
