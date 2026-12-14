import P.M80590
import P.M62028

set_option autoImplicit false
set_option pp.maxSteps 120
noncomputable section
namespace w581521.N.w303720
open Matrix Complex Filter Topology w581521.w063846 NormedSpace w581521.L
open scoped Matrix.Norms.Operator
variable {n : ℕ}

theorem w488423 (A : w427199 n ℝ) : HasSum (fun k : ℕ => (k.factorial⁻¹ : ℝ) • A ^ k) (exp A) := exp_series_hasSum_exp' (𝕂 := ℝ) A
theorem w115321 (A : w427199 n ℝ) (v : w295602 n ℝ) : HasSum (fun k : ℕ => (k.factorial⁻¹ : ℝ) • A ^ k *ᵥ v) (exp A *ᵥ v) := by
  have := (w488423 A).map (mulVec.addMonoidHomLeft v) (continuous_id.matrix_mulVec continuous_const)
  simp only [← smul_mulVec]
  exact this
theorem v654344 (D : w063846) : Continuous (ad D.L ℝ) := (w447472 D.L ℝ).continuous_of_finiteDimensional

theorem w638194 : w216394 := by
  refine ⟨fun n A => ⟨fun c v h => ?_, fun S h v w573381 => ?_, w755093 A⟩, fun D => ⟨?_, fun Z h => ?_⟩⟩
  · have e : ∀ k : ℕ, A ^ k *ᵥ v = c ^ k • v := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, h, smul_smul, pow_succ]
    refine (w115321 A v).unique ?_
    rw [Real.exp_eq_exp_ℝ]
    simpa only [e, smul_assoc] using (exp_series_hasSum_exp' (𝕂 := ℝ) c).smul_const v
  · refine S.closed_of_finiteDimensional.mem_of_tendsto (w115321 A v).tendsto_sum_nat
      (.of_forall fun m => sum_mem fun k _ => S.smul_mem _ ?_)
    induction k with
    | zero => simpa using w573381
    | succ k ih => rw [pow_succ', ← mulVec_mulVec]; exact h _ (ih (Finset.mem_range.2 (by simp at *; omega)))
  · exact (exp_continuous (𝔸 := w427199 D.n ℝ)).comp (v654344 D)
  · rw [(w488423 _).unique (hasSum_sum_of_ne_finset_zero (s := Finset.range 3) fun k hk => by
      rw [pow_eq_zero_of_le (by simpa using hk) h, smul_zero]), e2, w108612]
    ext i j
    simp [Finset.sum_range_succ, pow_two, Matrix.mul_apply, one_apply, apply_ite]

theorem w569409 : w563564 := by
  intro D K hK cp
  have := v654344 D
  obtain ⟨c, c0, h⟩ := (cp.prod (isCompact_sphere (0 : w295602 D.n ℝ) 1)).exists_forall_le'
    (f := fun p => p.2 ⬝ᵥ D.w569409 p.1 *ᵥ p.2) (continuous_snd.dotProduct (((continuous_const.matrix_mul (continuous_const.add
      (((this.comp continuous_fst).pow 2).const_smul (2 : ℝ)))).neg).matrix_mulVec continuous_snd)).continuousOn (a := 0)
    fun p hp => (connectedComponentIn_subset _ _ (hK hp.1)).2.dotProduct_mulVec_pos (ne_zero_of_mem_unit_sphere ⟨_, hp.2⟩)
  refine ⟨c, c0, fun x hx v => ?_⟩
  obtain rfl | v0 := eq_or_ne v 0
  · simp
  have n0 := norm_pos_iff.2 v0
  have := h (x, ‖v‖⁻¹ • v) ⟨hx, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm v0)⟩
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul, smul_eq_mul, ← mul_inv, ← div_eq_inv_mul,
    le_div_iff₀ (by positivity)] at this
  rwa [pow_two]

end w581521.N.w303720
