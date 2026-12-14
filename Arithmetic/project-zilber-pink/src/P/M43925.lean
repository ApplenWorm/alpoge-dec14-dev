module
public import Mathlib

@[expose] public section

open NumberField
open scoped BigOperators

noncomputable section

namespace w883580.Field

variable {L : Type*} [Field L] [NumberField L] {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [Fintype κ] [DecidableEq κ] in
theorem w110590 (ω : Module.Basis κ ℤ (𝓞 L)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (v : 𝓞 L) (j : κ), |(ω.repr v j : ℝ)| ≤ c * house (v : L) := by
  classical
  have : Finite κ := Module.Finite.finite_basis ω
  have := Fintype.ofFinite κ
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, ∀ (α : 𝓞 L) (i : L →+* ℂ),
      ‖(((integralBasis L).reindex (equivReindex L).symm).repr α i : ℂ)‖ ≤
        c₀ * house (algebraMap (𝓞 L) L α) :=
    ⟨_, house.basis_repr_norm_le_const_mul_house L⟩
  set b := RingOfIntegers.basis L
  have hb : ∀ (α : 𝓞 L) k, |(b.repr α k : ℝ)| ≤ max c₀ 0 * house (α : L) := by
    intro α k
    have := hc₀ α ((equivReindex L).symm k)
    simp only [Module.Basis.repr_reindex_apply, Equiv.symm_symm, Equiv.apply_symm_apply] at this
    rw [integralBasis_repr_apply] at this
    have h2 : ‖((algebraMap ℤ ℚ (b.repr α k) : ℚ) : ℂ)‖ = |(b.repr α k : ℝ)| := by
      simp
    rw [h2] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (house_nonneg _))
  have w354342 : ∀ (v : 𝓞 L) j, (ω.repr v j : ℝ) = ∑ k, (b.repr v k : ℝ) * (ω.repr (b k) j : ℝ) := by
    intro v j
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, map_zsmul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
      Int.cast_sum, Int.cast_mul]
  refine ⟨max c₀ 0 * ∑ j, ∑ k, |(ω.repr (b k) j : ℝ)|, by positivity, fun v j => ?_⟩
  rw [w354342]
  calc |∑ k, (b.repr v k : ℝ) * (ω.repr (b k) j : ℝ)|
      ≤ ∑ k, |(b.repr v k : ℝ)| * |(ω.repr (b k) j : ℝ)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        simp [abs_mul]
    _ ≤ ∑ k, max c₀ 0 * house (v : L) * |(ω.repr (b k) j : ℝ)| := by
        gcongr with k; exact hb v k
    _ = max c₀ 0 * house (v : L) * ∑ k, |(ω.repr (b k) j : ℝ)| := by rw [Finset.mul_sum]
    _ ≤ max c₀ 0 * house (v : L) * ∑ j, ∑ k, |(ω.repr (b k) j : ℝ)| := by
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun j => ∑ k, |(ω.repr (b k) j : ℝ)|)
            (fun _ _ => by positivity) (Finset.mem_univ j))
          (by have := house_nonneg (v : L); positivity)
    _ = _ := by ring

theorem w043525 (q : ℕ) [NeZero q] (a : ℤ) :
    ((Finset.univ : Finset (ZMod q)).filter fun t =>
      ((t + (a : ZMod q)).val : ℤ) ≠ t.val + a).card ≤ a.natAbs := by
  calc _ ≤ ((Finset.Ico ((q : ℤ) - a) q) ∪ Finset.Ico 0 (-a)).card := by
        apply Finset.card_le_card_of_injOn (fun t => ((t.val : ℕ) : ℤ))
        · intro t ht
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ht
          have h0 : (t + (a : ZMod q)) = (((t.val : ℤ) + a : ℤ) : ZMod q) := by
            push_cast; simp
          have h1 : ((t + (a : ZMod q)).val : ℤ) = ((t.val : ℤ) + a) % q := by
            rw [h0, ZMod.val_intCast]
          have hq : (t.val : ℤ) < q := by exact_mod_cast ZMod.val_lt t
          simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_Ico]
          by_contra w713276
          apply ht; rw [h1]; apply Int.emod_eq_of_lt <;> omega
        · intro x _ y _ h; simp only at h; exact ZMod.val_injective q (by exact_mod_cast h)
    _ ≤ (Finset.Ico ((q : ℤ) - a) q).card + (Finset.Ico 0 (-a)).card := Finset.card_union_le _ _
    _ ≤ _ := by rw [Int.card_Ico, Int.card_Ico]; omega
omit [DecidableEq κ] in
theorem w434060 (ω : Module.Basis κ ℤ (𝓞 L)) (y : κ → ℤ) :
    house ((ω.equivFun.symm y : 𝓞 L) : L) ≤ ∑ j, |(y j : ℝ)| * house (ω j : L) := by
  rw [Module.Basis.equivFun_symm_apply]
  push_cast
  refine (house_sum_le_sum_house _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [zsmul_eq_mul]
  refine (house_mul_le _ _).trans (le_of_eq ?_)
  rw [house_intCast, Int.cast_abs]

end w883580.Field
