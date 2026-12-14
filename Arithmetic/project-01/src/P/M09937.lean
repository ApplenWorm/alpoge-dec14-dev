import Mathlib
set_option autoImplicit false

namespace w249175.P.w237541

theorem v922057 {n E : Type} [Fintype n] [NormedAddCommGroup E] [NormedSpace ℝ E] (P : ((n → ℝ) × (n → ℝ)) ≃L[ℝ] E) (Λ : AddSubgroup E)
    (h : ∀ a, P a ∈ Λ ↔ ∃ l : (n → ℤ) × (n → ℤ), a = (fun i => (l.1 i : ℝ), fun i => (l.2 i : ℝ))) :
    DiscreteTopology Λ ∧ Submodule.span ℝ (Λ : Set E) = ⊤ := by
  classical
  constructor
  · refine discreteTopology_of_isOpen_singleton_zero ?_
    have e : ({0} : Set Λ) = (fun z : Λ => P.symm z.1) ⁻¹' Metric.ball 0 1 := by
      ext ⟨z, m⟩
      obtain ⟨a, rfl⟩ := P.surjective z
      obtain ⟨l, rfl⟩ := (h a).1 m
      simp only [Set.mem_singleton_iff, Set.mem_preimage, P.symm_apply_apply, mem_ball_zero_iff, Subtype.ext_iff,
        ZeroMemClass.coe_zero, map_eq_zero_iff P P.injective]
      refine ⟨fun z => by rw [z, norm_zero]; exact one_pos, fun b => ?_⟩
      have z : ∀ v : n → ℤ, ‖fun i => (v i : ℝ)‖ < 1 → (fun i => (v i : ℝ)) = 0 := fun v q => funext fun i => by
        have := (norm_le_pi_norm _ i).trans_lt q
        rw [Real.norm_eq_abs, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at this
        simp [this]
      exact Prod.ext (z _ ((norm_fst_le _).trans_lt b)) (z _ ((norm_snd_le _).trans_lt b))
    rw [e]
    exact Metric.isOpen_ball.preimage (by fun_prop)
  · refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨a, rfl⟩ := P.surjective z
    have e : a = ∑ i, a.1 i • ((Pi.single i 1, 0) : (n → ℝ) × (n → ℝ)) + ∑ i, a.2 i • ((0, Pi.single i 1) : (n → ℝ) × (n → ℝ)) := by
      ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [e, map_add, map_sum, map_sum]
    refine add_mem (Submodule.sum_mem _ fun i _ => ?_) (Submodule.sum_mem _ fun i _ => ?_) <;> rw [map_smul] <;>
      refine Submodule.smul_mem _ _ (Submodule.subset_span ((h _).2 ?_))
    · exact ⟨(Pi.single i 1, 0), by ext j <;> simp [Pi.single_apply]⟩
    · exact ⟨(0, Pi.single i 1), by ext j <;> simp [Pi.single_apply]⟩

theorem v343061 {n : Type} {a : (n → ℝ) × (n → ℝ)} {m : ℕ} (m0 : m ≠ 0) {l : (n → ℤ) × (n → ℤ)}
    (h : m • a = (fun i => (l.1 i : ℝ), fun i => (l.2 i : ℝ))) :
    ∃ q : (n → ℚ) × (n → ℚ), (fun i => (q.1 i : ℝ), fun i => (q.2 i : ℝ)) = a := by
  have z : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m0
  refine ⟨(fun i => l.1 i / m, fun i => l.2 i / m), Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
  · have : (m : ℝ) * a.1 i = l.1 i := by simpa using congrFun (congrArg Prod.fst h) i
    simp [← this, z]
  · have : (m : ℝ) * a.2 i = l.2 i := by simpa using congrFun (congrArg Prod.snd h) i
    simp [← this, z]

theorem v784864 {A B C E : ℂ} (F : ℂ) (a : A ≠ 0) (c : C ≠ 0) (h : A * E = 1 * B * C) : A⁻¹ * (B * F) = E * (C⁻¹ * F) := by
  rw [inv_mul_eq_iff_eq_mul₀ a, ← mul_assoc, h, one_mul, mul_assoc, mul_inv_cancel_left₀ c]

theorem w677465 {A E : ℂ} (F : ℂ) (e : E ≠ 0) : E * ((A * E)⁻¹ * F) = A⁻¹ * F := by
  rw [mul_inv_rev, mul_assoc, mul_inv_cancel_left₀ e]

end w249175.P.w237541
