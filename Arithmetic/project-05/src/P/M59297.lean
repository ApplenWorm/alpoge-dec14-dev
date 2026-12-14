module
public import Mathlib

@[expose] public section

noncomputable section
namespace w387988.w430892.w320174

theorem w812602 {E : Type} [Field E] {g p : ℕ} (lam : Fin p → Fin g → E) (μ : Fin g → E)
    (h : ∀ v : Fin g → E, (∀ b, ∑ a, lam b a * v a = 0) → ∑ a, μ a * v a = 0) :
    ∃ c : Fin p → E, μ = ∑ b, c b • lam b := by
  classical
  let f : (Fin g → E) →ₗ[E] (Fin p → E) := Matrix.mulVecLin (Matrix.of lam)
  let φ : Module.Dual E (Fin g → E) :=
    { toFun := fun v => ∑ a, μ a * v a
      map_add' := fun v w => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by simp [Finset.mul_sum, mul_left_comm] }
  have hφ : φ ∈ (LinearMap.ker f).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro w hw
    refine h w fun b => ?_
    have := congrFun (LinearMap.mem_ker.1 hw) b
    simpa [f, Matrix.mulVec, dotProduct] using this
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hφ
  obtain ⟨ψ, hψ⟩ := hφ
  refine ⟨fun b => ψ (Pi.single b 1), ?_⟩
  funext a
  have h1 : μ a = φ (Pi.single a 1) := by simp [φ, Pi.single_apply]
  have h2 : f (Pi.single a 1) = ∑ b, lam b a • Pi.single b (1 : E) := by
    funext b'
    simp [f, Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_apply]
  rw [h1, ← hψ, LinearMap.dualMap_apply, h2, map_sum]
  simp [Finset.sum_apply, mul_comm]

theorem w773106 {E L : Type} [Field E] [Field L] [Algebra E L] {g p : ℕ} (lam : Fin p → Fin g → E)
    (v : Fin p → E) (u : Fin g → L) (h : ∀ b, ∑ a, lam b a • u a = algebraMap E L (v b)) :
    ∃ u' : Fin g → E, ∀ b, ∑ a, lam b a * u' a = v b := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual E L, φ 1 ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact one_ne_zero ((Module.forall_dual_apply_eq_zero_iff E (1 : L)).1 hc)
  refine ⟨fun a => (φ 1)⁻¹ * φ (u a), fun b => ?_⟩
  have := congrArg φ (h b)
  rw [map_sum, Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul] at this
  simp only [map_smul, smul_eq_mul] at this
  rw [show ∑ a, lam b a * ((φ 1)⁻¹ * φ (u a)) = (φ 1)⁻¹ * ∑ a, lam b a * φ (u a) by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring, this]
  field_simp

end w387988.w430892.w320174
