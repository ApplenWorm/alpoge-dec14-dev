module
public import P.M20894

@[expose] public section

namespace w439130.w966260.Loc
open NumberField

theorem w372887 {L : Type} [Field L] [NumberField L] (φ : L →+* ℂ) (x : L) :
    ‖φ x‖ ≤ house x := by
  unfold house
  rw [← NumberField.canonicalEmbedding.apply_at]
  exact norm_le_pi_norm _ φ

theorem w835056 {L : Type} [Field L] [NumberField L] (y : 𝓞 L) :
    ∏ σ : L →ₐ[ℚ] ℂ, ‖σ (y : L)‖ = |((Algebra.norm ℤ y : ℤ) : ℝ)| := by
  have h1 : ((Algebra.norm ℤ y : ℤ) : ℚ) = Algebra.norm ℚ (y : L) := Algebra.coe_norm_int y
  have h2 : |((Algebra.norm ℤ y : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (y : L))‖ := by
    rw [← h1]
    simp
  rw [h2, Algebra.norm_eq_prod_embeddings ℚ ℂ (y : L), norm_prod]

theorem w800604 : w177309 := by
  intro L _ _ δ x H hδ hx hx0 hH w115161
  classical
  let y : 𝓞 L := ⟨x, hx⟩
  have hyx : (y : L) = x := rfl
  have hy0 : y ≠ 0 := by
    intro h
    apply hx0
    rw [← hyx, h]
    simp
  have hm0 : Algebra.norm ℤ y ≠ 0 := Algebra.norm_ne_zero_iff.mpr hy0
  have w728137 := w835056 y
  have hd : Fintype.card (L →ₐ[ℚ] ℂ) = Module.finrank ℚ L := AlgHom.card ℚ L ℂ
  have hle : ∀ σ : L →ₐ[ℚ] ℂ, ‖σ (y : L)‖ ≤ Real.exp H :=
    fun σ => (w372887 σ.toRingHom x).trans w115161
  refine ⟨(Algebra.norm ℤ y).natAbs, Int.natAbs_pos.mpr hm0, ?_, ?_, ?_⟩
  · have hN : (((Algebra.norm ℤ y).natAbs : ℕ) : ℝ) ≤ Real.exp H ^ Module.finrank ℚ L := by
      rw [Nat.cast_natAbs, Int.cast_abs, ← w728137, ← hd, ← Finset.card_univ, ← Finset.prod_const]
      gcongr with σ
      exact hle σ
    have w128625 : (0 : ℝ) < ((Algebra.norm ℤ y).natAbs : ℝ) := by
      exact_mod_cast Int.natAbs_pos.mpr hm0
    calc Real.log ((Algebra.norm ℤ y).natAbs : ℝ)
        ≤ Real.log (Real.exp H ^ Module.finrank ℚ L) := Real.log_le_log w128625 hN
      _ = Module.finrank ℚ L * H := by rw [Real.log_pow, Real.log_exp]
      _ ≤ δ * H := mul_le_mul_of_nonneg_right (by exact_mod_cast hδ) hH
  · obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {y}))
    rw [Ideal.absNorm_span_singleton] at hz
    have w811480 : (((Algebra.norm ℤ y).natAbs : ℕ) : L) = (z : L) * x := by
      rw [← hyx]
      have := congrArg (fun t : 𝓞 L => (t : L)) hz
      simpa using this.symm
    have w157548 : (((Algebra.norm ℤ y).natAbs : ℕ) : L) / x = (z : L) := by
      rw [div_eq_iff hx0, w811480]
    rw [w157548]
    exact z.isIntegral_coe
  · intro τ
    let τ' : L →ₐ[ℚ] ℂ := τ.toRatAlgHom
    have hτ : τ' (y : L) = τ x := rfl
    have hsplit : ‖τ' (y : L)‖ * ∏ σ ∈ (Finset.univ : Finset (L →ₐ[ℚ] ℂ)).erase τ', ‖σ (y : L)‖ = ∏ σ : L →ₐ[ℚ] ℂ, ‖σ (y : L)‖ :=
      Finset.mul_prod_erase _ (fun σ : L →ₐ[ℚ] ℂ => ‖σ (y : L)‖) (Finset.mem_univ τ')
    have hk : ((Finset.univ : Finset (L →ₐ[ℚ] ℂ)).erase τ').card ≤ Module.finrank ℚ L := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hd]
      exact Nat.sub_le _ _
    have w383500 : (((Finset.univ : Finset (L →ₐ[ℚ] ℂ)).erase τ').card : ℝ) ≤ δ := by exact_mod_cast hk.trans hδ
    have w220781 : ∏ σ ∈ (Finset.univ : Finset (L →ₐ[ℚ] ℂ)).erase τ', ‖σ (y : L)‖ ≤ Real.exp H ^ ((Finset.univ : Finset (L →ₐ[ℚ] ℂ)).erase τ').card := by
      rw [← Finset.prod_const]
      gcongr with σ
      exact hle σ
    have w313712 : (1 : ℝ) ≤ |((Algebra.norm ℤ y : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
    have key : 1 ≤ ‖τ x‖ * Real.exp (((Finset.univ : Finset (L →ₐ[ℚ] ℂ)).erase τ').card * H) := by
      rw [Real.exp_nat_mul, ← hτ]
      calc (1 : ℝ) ≤ |((Algebra.norm ℤ y : ℤ) : ℝ)| := w313712
        _ = ‖τ' (y : L)‖ * ∏ σ ∈ (Finset.univ : Finset (L →ₐ[ℚ] ℂ)).erase τ', ‖σ (y : L)‖ := by rw [hsplit, w728137]
        _ ≤ ‖τ' (y : L)‖ * Real.exp H ^ ((Finset.univ : Finset (L →ₐ[ℚ] ℂ)).erase τ').card :=
          mul_le_mul_of_nonneg_left w220781 (norm_nonneg _)
    have hinv : Real.exp (((Finset.univ : Finset (L →ₐ[ℚ] ℂ)).erase τ').card * H) *
        Real.exp (-(((Finset.univ : Finset (L →ₐ[ℚ] ℂ)).erase τ').card * H)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h3 := mul_le_mul_of_nonneg_right key (Real.exp_pos (-(((Finset.univ : Finset (L →ₐ[ℚ] ℂ)).erase τ').card * H))).le
    rw [one_mul, mul_assoc, hinv, mul_one] at h3
    refine le_trans (Real.exp_le_exp.mpr (neg_le_neg ?_)) h3
    exact mul_le_mul_of_nonneg_right w383500 hH

end w439130.w966260.Loc
