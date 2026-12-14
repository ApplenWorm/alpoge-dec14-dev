import Mathlib
import P.M33870
import P.M20871

namespace v648205.w538264

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private theorem w094174 (c : w043154 K) (J : Ideal (𝓞 K)) (k : ℕ) :
    c.toFun (J ^ k) = c.toFun J ^ k := by
  induction k with
  | zero => simp [Ideal.one_eq_top, c.map_top]
  | succ k ih => rw [pow_succ, c.map_mul, ih, pow_succ]

private theorem w063713 (c : w043154 K) (γ : 𝓞 K) (w528902 : γ ≠ 0)
    (hγ : γ - 1 ∈ c.modulus) : c.toFun (Ideal.span {γ ^ 2}) = 1 := by
  have hβ : γ ^ 2 - 1 ∈ c.modulus := by
    have e : γ ^ 2 - 1 = (γ - 1) * (γ + 1) := by ring
    rw [e]
    exact Ideal.mul_mem_right _ _ hγ
  rw [c.map_span _ (pow_ne_zero _ w528902) hβ]
  apply Finset.prod_eq_one
  intro v _
  unfold w527396
  have hK : (γ : K) ≠ 0 := by exact_mod_cast w528902
  have w713276 : embedding_of_isReal v.2 (γ : K) ≠ 0 := (map_ne_zero _).mpr hK
  have hpos : 0 < embedding_of_isReal v.2 (γ : K) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 w713276))
  push_cast
  rw [map_pow]
  simp [hpos]

theorem v553956 (c : w043154 K) :
    ∃ n : ℕ, 0 < n ∧ ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I c.modulus → c.toFun I ^ n = 1 := by
  classical
  have : Finite (𝓞 K ⧸ c.modulus) :=
    Ideal.finiteQuotientOfFreeOfNeBot c.modulus c.w980209
  have hh : 0 < Nat.card (ClassGroup (𝓞 K)) := Nat.card_pos
  have hφ : 0 < Nat.card (𝓞 K ⧸ c.modulus)ˣ := Nat.card_pos
  refine ⟨Nat.card (ClassGroup (𝓞 K)) * (2 * Nat.card (𝓞 K ⧸ c.modulus)ˣ), by positivity, ?_⟩
  intro I hI hcop
  have hI0 : I ∈ nonZeroDivisors (Ideal (𝓞 K)) := mem_nonZeroDivisors_of_ne_zero hI
  have w060340 : I ^ Nat.card (ClassGroup (𝓞 K)) ∈ nonZeroDivisors (Ideal (𝓞 K)) := pow_mem hI0 _
  have w300189 : Submodule.IsPrincipal (I ^ Nat.card (ClassGroup (𝓞 K))) := by
    rw [← ClassGroup.mk0_eq_one_iff w060340]
    have e : ClassGroup.mk0 ⟨I ^ Nat.card (ClassGroup (𝓞 K)), w060340⟩ =
        ClassGroup.mk0 ⟨I, hI0⟩ ^ Nat.card (ClassGroup (𝓞 K)) := by
      rw [← map_pow]
      rfl
    rw [e, pow_card_eq_one']
  obtain ⟨α, hα⟩ : ∃ α : 𝓞 K, I ^ Nat.card (ClassGroup (𝓞 K)) = Ideal.span {α} :=
    ⟨Submodule.IsPrincipal.generator _,
      (Submodule.IsPrincipal.span_singleton_generator (I ^ Nat.card (ClassGroup (𝓞 K)))).symm⟩
  have w556402 : I ^ Nat.card (ClassGroup (𝓞 K)) ≠ ⊥ := pow_ne_zero _ hI
  have hα0 : α ≠ 0 := by
    rintro rfl
    apply w556402
    rw [hα]
    simp
  have w627120 : IsCoprime (Ideal.span {α}) c.modulus := hα ▸ hcop.pow_left
  have h1 : (1 : 𝓞 K) ∈ Ideal.span {α} ⊔ c.modulus := by
    rw [Ideal.isCoprime_iff_sup_eq.mp w627120]
    exact Submodule.mem_top
  obtain ⟨a, b, hb, hab⟩ := Ideal.mem_span_singleton_sup.mp h1
  have hu : IsUnit (Ideal.Quotient.mk c.modulus α) := by
    refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk c.modulus a) ?_
    rw [← map_mul, mul_comm, ← map_one (Ideal.Quotient.mk c.modulus), Ideal.Quotient.eq]
    have e : a * α - 1 = -b := by rw [← hab]; ring
    rw [e]
    exact neg_mem hb
  have w462571 : α ^ Nat.card (𝓞 K ⧸ c.modulus)ˣ - 1 ∈ c.modulus := by
    rw [← Ideal.Quotient.eq, map_pow, map_one]
    have e := congrArg Units.val (pow_card_eq_one' (x := hu.unit))
    rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one] at e
    exact e
  rw [← w094174, pow_mul, hα, Ideal.span_singleton_pow, pow_mul']
  exact w063713 c _ (pow_ne_zero _ hα0) w462571

end

end v648205.w538264
