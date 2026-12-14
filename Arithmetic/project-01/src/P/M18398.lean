import Mathlib

set_option autoImplicit false
open MvPolynomial

namespace w675311.w344859
variable {N : ℕ} {k : Type} [Field k]

theorem shift (x : Fin N → k) (i : Fin N) (q : MvPolynomial (Fin N) k) :
    pderiv i (aeval (fun i => X i - C (x i)) q : MvPolynomial (Fin N) k) = aeval (fun i => X i - C (x i)) (pderiv i q) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, Derivation.leibniz, hp, aeval_X, map_add, map_sub, smul_eq_mul, pderiv_C, sub_zero, pderiv_X,
      Pi.single_apply]
    split_ifs <;> simp

theorem v388482 (m : Ideal (MvPolynomial (Fin N) k)) (i : Fin N) (r : ℕ) : ∀ f ∈ m ^ (r + 1), pderiv i f ∈ m ^ r := by
  induction r with
  | zero => exact fun f _ => by simp
  | succ r ih =>
    intro f hf
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf (fun a ha b hb => ?_) fun a b ha hb => ?_
    · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha) ?_
      rw [pow_succ, mul_comm b]
      exact Ideal.mul_mem_mul (ih a ha) hb
    · rw [map_add]
      exact Ideal.add_mem _ ha hb

theorem w360058 (w : Fin N → MvPolynomial (Fin N) k) (a b : MvPolynomial (Fin N) k) :
    ∑ i, pderiv i (a * b) * w i = a * ∑ i, pderiv i b * w i + b * ∑ i, pderiv i a * w i := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

theorem v537254 [CharZero k] {c : ℕ} (κ : Fin c → Fin N) (x : Fin N → k) (Δ : MvPolynomial (Fin N) k) (hΔ : eval x Δ ≠ 0)
    (w : Fin N → Fin N → MvPolynomial (Fin N) k) (hw : ∀ j i, i ∉ Set.range κ → w j i = if i = j then Δ else 0)
    (I : Ideal (MvPolynomial (Fin N) k)) (hI : ∀ f ∈ I, eval x f = 0) (hW : ∀ j, ∀ f ∈ I, ∑ i, pderiv i f * w j i ∈ I)
    (r : ℕ) : ∀ q : MvPolynomial (Fin N) k, (∀ α ∈ q.support, α.degree < r ∧ ∀ i, α (κ i) = 0) →
      aeval (fun i => X i - C (x i)) q ∈ I ⊔ RingHom.ker (eval x) ^ r → q = 0 := by
  induction r with
  | zero => exact fun q h _ => MvPolynomial.ext _ _ fun α => by_contra fun z => (h α (mem_support_iff.2 z)).1.not_ge (Nat.zero_le _)
  | succ r ih =>
    intro q h hq
    have up : ∀ j, ∀ β ∈ (pderiv j q).support, β + Finsupp.single j 1 ∈ q.support := fun j β b => by
      rw [mem_support_iff] at b ⊢
      rw [coeff_pderiv] at b
      exact left_ne_zero_of_mul b
    have z0 : ∀ j ∈ Set.range κ, pderiv j q = 0 := by
      rintro _ ⟨i, rfl⟩
      refine MvPolynomial.ext _ _ fun β => by_contra fun z => ?_
      simpa using (h _ (up _ β (mem_support_iff.2 z))).2 i
    have w617143 : ∀ j, pderiv j q = 0 := fun j => by
      by_cases hj : j ∈ Set.range κ
      · exact z0 j hj
      refine ih _ (fun β b => ?_) ?_
      · obtain ⟨h1, h2⟩ := h _ (up j β b)
        rw [map_add, Finsupp.degree_single] at h1
        exact ⟨by omega, fun i => (Nat.add_eq_zero_iff.1 (h2 i)).1⟩
      obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 hq
      have s : ∑ i, pderiv i (a + b) * w j i ∈ I ⊔ RingHom.ker (eval x) ^ r := by
        simp only [map_add, add_mul, Finset.sum_add_distrib]
        exact Submodule.add_mem_sup (hW j a ha) (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (v388482 _ i r b hb))
      rw [e, Finset.sum_eq_single j (fun i _ ne => ?_) (fun n => (n (Finset.mem_univ _)).elim), hw j j hj, ite_eq_left rfl,
        shift] at s
      · generalize (aeval (fun i => X i - C (x i)) (pderiv j q) : MvPolynomial (Fin N) k) = t at s ⊢
        obtain ⟨y, hy⟩ : ∃ y, y = 1 - C (eval x Δ)⁻¹ * Δ := ⟨_, rfl⟩
        have w223984 : y ∈ RingHom.ker (eval x) := by
          rw [RingHom.mem_ker, hy, map_sub, map_mul, eval_C, inv_mul_cancel₀ hΔ, map_one, sub_self]
        obtain ⟨u, hu⟩ := one_sub_dvd_one_sub_pow y r
        have e' : t = (C (eval x Δ)⁻¹ * u) * (t * Δ) + t * y ^ r := by
          rw [show (1 : MvPolynomial (Fin N) k) - y = C (eval x Δ)⁻¹ * Δ by rw [hy]; ring] at hu
          linear_combination t * hu
        rw [e']
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ s)
          (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow w223984 r)))
      · by_cases hi : i ∈ Set.range κ
        · rw [shift, z0 i hi, map_zero, zero_mul]
        · rw [hw j i hi, ite_eq_right ne, mul_zero]
    have e : q = C (q.coeff 0) := by
      refine MvPolynomial.ext _ _ fun α => ?_
      rw [coeff_C]
      split_ifs with a
      · rw [a]
      obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 a
      have le : Finsupp.single j 1 ≤ α := Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero (Ne.symm hj))
      have := coeff_pderiv (i := j) q (α - Finsupp.single j 1)
      rw [w617143, tsub_add_cancel_of_le le] at this
      exact (mul_eq_zero.1 this.symm).resolve_right (Nat.cast_add_one_ne_zero _)
    have v : I ⊔ RingHom.ker (eval x) ^ (r + 1) ≤ RingHom.ker (eval x) :=
      sup_le hI (Ideal.pow_le_self (Nat.succ_ne_zero r))
    have := v hq
    rw [e, aeval_C, RingHom.mem_ker, algebraMap_eq, eval_C] at this
    rw [e, this, map_zero]

theorem v105279 {L : Type} [Field L] [Algebra k L] (x : Fin N → L) (h : MvPolynomial (Fin N) L) (hx : eval x h ≠ 0)
    (g : (L →ₗ[k] k) → MvPolynomial (Fin N) k) (hg : ∀ π α, (g π).coeff α = π (h.coeff α)) :
    ∃ π, eval₂ (algebraMap k L) x (g π) ≠ 0 := by
  classical
  by_contra! z
  let B := Module.Basis.ofVectorSpace k L
  have e : h = ∑ b ∈ h.support.biUnion fun α => (B.repr (h.coeff α)).support,
      C (B b) * map (algebraMap k L) (g (B.coord b)) := by
    refine MvPolynomial.ext _ _ fun α => ?_
    have s : (B.repr (h.coeff α)).support ⊆ h.support.biUnion fun α => (B.repr (h.coeff α)).support := fun b m =>
      Finset.mem_biUnion.2 ⟨α, mem_support_iff.2 fun y => by simp [y] at m, m⟩
    rw [coeff_sum]
    refine (B.linearCombination_repr _).symm.trans ?_
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ s (fun i a => a • B i) fun _ _ => zero_smul _ _]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [coeff_C_mul, coeff_map, hg, Module.Basis.coord_apply, Algebra.smul_def, mul_comm]
  refine hx ?_
  rw [e, map_sum]
  exact Finset.sum_eq_zero fun b _ => by rw [map_mul, eval_map, z, mul_zero]

end w675311.w344859
