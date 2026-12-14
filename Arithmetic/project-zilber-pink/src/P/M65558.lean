import P.M76023
import P.M91952

set_option autoImplicit false
noncomputable section
namespace w581521.w209888.w119390
open NumberField Height Finset
open Module (finrank)
open scoped IntermediateField
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {H : ℝ}

theorem w800825 (j τ : L →+* ℂ) : ∃ s : ℂ ≃+* ℂ, ∀ y, s (j y) = τ y :=
  have : Countable L := (Module.finBasis ℚ L).equivFun.injective.countable
  ((w810138.F.w094303 j.fieldRange j.rangeRestrictFieldEquiv.surjective.countable).1
    (τ.comp j.rangeRestrictFieldEquiv.symm.toRingHom)).imp fun _ e y =>
      (e (j.rangeRestrictFieldEquiv y)).trans (congrArg τ (j.rangeRestrictFieldEquiv.symm_apply_apply y))
theorem w592996 {z : Fin 2 → K} (z0 : z ≠ 0) (a : ∀ i, IsIntegral ℤ (z i)) (b : ∀ (φ : K →+* ℂ) i, ‖φ (z i)‖ ≤ H) :
    mulHeight z ≤ H ^ finrank ℚ K := by
  have p : ∀ v : InfinitePlace K, 0 ≤ ⨆ i, v (z i) := fun v => Real.iSup_nonneg fun _ => apply_nonneg v _
  rw [NumberField.mulHeight_eq z0, ← InfinitePlace.sum_mult_eq, ← prod_pow_eq_pow_sum]
  exact (mul_le_of_le_one_right (prod_nonneg fun v _ => pow_nonneg (p v) _) ((eq_inv_of_mul_eq_one_right
    (absNorm_mul_finprod_finitePlace_eq_one (x := fun i => (⟨z i, a i⟩ : 𝓞 K)) fun w => z0 (funext fun i =>
      congrArg (algebraMap (𝓞 K) K) (congrFun w i)))).trans_le (Nat.cast_inv_le_one _))).trans
    (prod_le_prod₀ (fun v _ => pow_nonneg (p v) _) fun v _ => pow_le_pow_left₀ (p v)
      (ciSup_le fun i => (v.norm_embedding_eq _).symm.trans_le (b _ i)) _)
theorem w914569 (φ : K →+* ℂ) (x : K) : ‖φ x‖ ≤ mulHeight₁ x := by
  classical
  have m : ∀ a b : ℝ, 1 ≤ a → 1 ≤ b → 1 ≤ a * b := fun _ _ => one_le_mul_of_one_le_of_one_le
  rw [NumberField.mulHeight₁_eq, ← mul_prod_erase _ _ (mem_univ (InfinitePlace.mk φ)), mul_assoc]
  exact ((le_max_left _ 1).trans (le_self_pow₀ (le_max_right _ _) InfinitePlace.mult_ne_zero)).trans
    (le_mul_of_one_le_right (by positivity) (m _ _ (prod_induction _ (1 ≤ ·) m le_rfl fun _ _ =>
      one_le_pow₀ (le_max_right _ _)) (finprod_induction (1 ≤ ·) le_rfl m fun _ => le_max_right _ _)))
theorem w161048 [Algebra K L] [Module.Finite K L] (j : L →+* ℂ) {x : K} {d : L} (d0 : d ≠ 0)
    (h : ∀ b ∈ ({j d, j d * j (algebraMap K L x)} : Set ℂ), IsIntegral ℤ b ∧ ∀ s : ℂ ≃+* ℂ, ‖s b‖ ≤ H) :
    mulHeight₁ x ≤ H ^ finrank ℚ K := by
  have k : ∀ y, j y ∈ ({j d, j d * j (algebraMap K L x)} : Set ℂ) → IsIntegral ℤ (Algebra.norm K y) ∧
      ∀ φ : K →+* ℂ, ‖φ (Algebra.norm K y)‖ ≤ H ^ finrank K L := fun y c =>
    ⟨Algebra.isIntegral_norm K ((isIntegral_algHom_iff j.toIntAlgHom j.injective).1 (h _ c).1), fun φ => by
      let _ := φ.toAlgebra
      rw [show φ _ = _ from Algebra.norm_eq_prod_embeddings K ℂ y, norm_prod, ← AlgHom.card K L ℂ, ← card_univ, ← prod_const]
      exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun τ _ => (w800825 j τ.toRingHom).elim fun s e =>
        (congrArg norm (e y)).symm.trans_le ((h _ c).2 s)⟩
  have a := k d (.inl rfl)
  have b := k (d * algebraMap K L x) (.inr (map_mul j _ _))
  have n := (Algebra.norm_ne_zero_iff (R := K)).2 d0
  have := w592996 (z := ![Algebra.norm K (d * algebraMap K L x), Algebra.norm K d]) (fun w => n (congrFun w 1))
    (Fin.forall_fin_two.2 ⟨b.1, a.1⟩) fun φ => Fin.forall_fin_two.2 ⟨b.2 φ, a.2 φ⟩
  rw [← mulHeight₁_div_eq_mulHeight, map_mul, Algebra.norm_algebraMap, mul_div_cancel_left₀ _ n, mulHeight₁_pow,
    pow_right_comm] at this
  exact le_of_pow_le_pow_left₀ Module.finrank_pos.ne' (pow_nonneg ((norm_nonneg _).trans ((h _ (.inl rfl)).2 (.refl ℂ))) _) this
theorem w671154 : w766726 := fun r => ⟨r + 2, fun k x B f w858269 h => by
  have : NumberField k := { to_finiteDimensional := f }
  have a : ∀ i, mulHeight₁ (⟨x i, (h i).1⟩ : k) ≤ Real.exp (finrank ℚ k * B) := fun i => by
    obtain ⟨d, d0, c⟩ := (h i).2
    have := IntermediateField.adjoin.finiteDimensional (K := k) (c d (.inl rfl)).1.tower_top
    have := NumberField.of_module_finite k k⟮d⟯
    rw [Real.exp_nat_mul]
    exact w161048 (algebraMap k⟮d⟯ ℂ) (d := IntermediateField.AdjoinSimple.gen k d) (fun w => d0 (congrArg Subtype.val w)) c
  choose s s0 s1 s2 using fun i => exists_nat_le_mulHeight₁ (⟨x i, (h i).1⟩ : k)
  have w109557 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have b : ∀ t : ℕ, t ≤ 2 ^ r → t * (finrank ℚ k * B) ≤ (finrank ℚ k + B + 2) ^ (r + 2) := fun t c => by
    rw [pow_add]
    exact mul_le_mul ((show (t : ℝ) ≤ 2 ^ r by exact_mod_cast c).trans (pow_le_pow_left₀ zero_le_two (by linarith) r))
      (by nlinarith [mul_nonneg w109557 w858269]) (by positivity) (by positivity)
  refine ⟨∏ i, s i, prod_pos fun i _ => Nat.pos_of_ne_zero (s0 i), ?_, fun i => ⟨?_, fun σ => ?_⟩⟩
  · rw [Nat.cast_prod, Real.log_prod fun i _ => Nat.cast_ne_zero.2 (s0 i)]
    refine (sum_le_card_nsmul _ _ _ fun i _ => (Real.log_le_iff_le_exp (Nat.cast_pos.2 (Nat.pos_of_ne_zero (s0 i)))).2
      ((s1 i).trans (a i))).trans ?_
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact b r Nat.lt_two_pow_self.le
  · have := map_isIntegral_int (algebraMap k ℂ) (s2 i)
    rw [map_mul, map_natCast] at this
    rw [← prod_erase_mul _ _ (mem_univ i), Nat.cast_mul, mul_assoc]
    exact (isIntegral_natCast _).mul this
  · exact (w914569 (σ.toRingHom.comp (algebraMap k ℂ)) ⟨x i, (h i).1⟩).trans ((a i).trans (Real.exp_le_exp.2
      (by simpa only [Nat.cast_one, one_mul] using b 1 Nat.one_le_two_pow)))⟩

end w581521.w209888.w119390
