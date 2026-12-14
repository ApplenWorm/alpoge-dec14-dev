module
public import P.M46447

@[expose] public section
namespace w387988

open UpperHalfPlane

theorem w899367.w258938 {N A : ℕ} {f : ℍ → ℂ} {β : ℕ → ℂ} (hN : 0 < N)
    (h : w899367 N A f β) (τ : ℍ) :
    Summable fun n => ‖β n * Function.Periodic.qParam N τ ^ n‖ := by
  obtain ⟨-, hs⟩ := h
  have hτ' : 0 < ((τ : ℂ) / 2).im := by
    simpa [Complex.div_ofNat_im] using half_pos τ.im_pos
  set τ' : ℍ := ⟨(τ : ℂ) / 2, hτ'⟩
  set w := Function.Periodic.qParam N τ'
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hw : ‖w‖ < 1 := Function.Periodic.norm_qParam_lt_one hN' τ'.im_pos
  have hsq : Function.Periodic.qParam N τ = w ^ 2 := by
    simp only [w, Function.Periodic.qParam, sq, ← Complex.exp_add]
    congr 1
    simp only [τ']
    ring
  have hlim := ((hs τ').summable.tendsto_atTop_zero).norm
  have w000881 : ∀ᶠ n in Filter.atTop, ‖β n * w ^ n‖ < 1 := by
    simpa using hlim.eventually (gt_mem_nhds (by simp))
  refine Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_lt_one (norm_nonneg w) hw) ?_
  filter_upwards [w000881] with n hn
  rw [norm_norm, hsq, ← pow_mul, mul_comm 2 n, pow_mul', sq, mul_pow, ← mul_assoc, norm_mul,
    norm_pow]
  calc ‖β n * w ^ n‖ * ‖w‖ ^ n ≤ 1 * ‖w‖ ^ n := by gcongr
    _ = ‖w‖ ^ n := one_mul _

theorem w899367.w139469 {N A : ℕ} {f : ℍ → ℂ} {β : ℕ → ℂ} (h : w899367 N A f β)
    (e : ℕ) : w899367 N (A + e) f fun n => if e ≤ n then β (n - e) else 0 := by
  obtain ⟨hf, hs⟩ := h
  refine ⟨hf, fun τ => ?_⟩
  set q := Function.Periodic.qParam N τ
  have h1 : HasSum (fun n => (if e ≤ n + e then β (n + e - e) else 0) * q ^ (n + e))
      (q ^ (A + e) * f τ) := by
    convert (hs τ).mul_left (q ^ e) using 1
    · funext n
      simp only [le_add_iff_nonneg_left, zero_le, ite_true, Nat.add_sub_cancel]
      ring
    · ring
  have h2 := (hasSum_nat_add_iff (f := fun n => (if e ≤ n then β (n - e) else 0) * q ^ n) e).mp h1
  have h0 : ∑ i ∈ Finset.range e, (if e ≤ i then β (i - e) else 0) * q ^ i = 0 :=
    Finset.sum_eq_zero fun i hi => by simp [not_le.mpr (Finset.mem_range.mp hi)]
  rwa [h0, add_zero] at h2

end w387988
