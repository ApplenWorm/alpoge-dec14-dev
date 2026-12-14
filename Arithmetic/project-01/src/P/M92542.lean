import P.M18148

set_option autoImplicit false

open MvPolynomial

attribute [local irreducible] w675311.w141595 w675311.w547636

theorem w675311.w192086 : w675311.v119115 → w675311.w191989 → w675311.w755805 := by
  intro _ w281353 k E _ _ _ _ p m A τ δ₀ δ y hb hr hδ s N n d N' d' r q e' l S J' _ u u' θ ϑ ν e F G' P g t M hs hF hf
  obtain ⟨u₁, h⟩ := w281353 s N n d u u' e
  obtain ⟨B, h⟩ := h k E p m A τ δ₀ δ y hb hr hδ N' d' r q e' l S J' θ ϑ ν F G' P g hs hF hf
  generalize w675311.w547636 g.val F = H at h ⊢
  let z : Option (Option (Fin p) × H.support) → A := fun o =>
    o.elim 1 fun w => w.1.elim (H.coeff w.2) fun i => ∑ c, M i c * δ c (H.coeff w.2)
  let ε := Fintype.equivFin (Option (Option (Fin p) × H.support))
  refine ⟨_, fun β => z (ε.symm β) ^ (u₁ + 1), fun C hC β => pow_mem ?_ _, B ^ 2, fun φ j I => ?_⟩
  · obtain _ | ⟨_ | i, α⟩ := ε.symm β
    exacts [C.one_mem, (hC α).1, (hC α).2 i]
  obtain ⟨o, ho⟩ := Finite.exists_max fun o => ‖φ (z o)‖
  have r1 : 1 ≤ ‖φ (z o)‖ := le_trans (le_of_eq (by rw [show z none = 1 from rfl, map_one, norm_one])) (ho none)
  have := h φ t j (fun i c => φ (M (I i) c)) _ _ r1 (zero_lt_one.trans_le r1) fun α => by
    by_cases w : α ∈ H.support
    · refine ⟨ho (some (none, ⟨α, w⟩)), fun i => le_trans (le_of_eq (congrArg _ ?_)) (ho (some (some (I i), ⟨α, w⟩)))⟩
      exact (Finset.sum_congr rfl fun c _ => (map_mul φ _ _).symm).trans (map_sum φ _ _).symm
    · simp only [notMem_support_iff.1 w, map_zero, mul_zero, Finset.sum_const_zero, norm_zero]
      exact ⟨norm_nonneg _, fun _ => norm_nonneg _⟩
  have le := Finset.single_le_sum (f := fun β => ‖φ (z (ε.symm β) ^ (u₁ + 1))‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ (ε o))
  generalize ∑ β, ‖φ (z (ε.symm β) ^ (u₁ + 1))‖ ^ 2 = T at le ⊢
  rw [Equiv.symm_apply_apply, map_pow, norm_pow] at le
  rw [map_pow, norm_pow, ← pow_mul, mul_left_comm, mul_comm 2, pow_mul, ← mul_pow]
  refine (pow_le_pow_left₀ (by positivity) this 2).trans ?_
  rw [mul_pow, ← pow_mul, mul_comm j, pow_mul, mul_assoc B, ← pow_succ, mul_pow, mul_assoc (B ^ 2)]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (le.trans
    (le_mul_of_one_le_left ((sq_nonneg _).trans le) (le_add_of_nonneg_right (sq_nonneg _)))) (sq_nonneg _)) j) (sq_nonneg _)
