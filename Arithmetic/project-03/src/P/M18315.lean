module
public import P.M07010

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField w439130

theorem w946334 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (w : InfinitePlace F) :
    |(Algebra.norm ℤ x : ℝ)| ≤ w (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) := by
  have h := norm_norm_le_norm_mul_house_pow (x : F) w.embedding
  rw [InfinitePlace.norm_embedding_eq, ← Rat.norm_cast_real, Real.norm_eq_abs,
    ← Algebra.coe_norm_int] at h
  simpa using h

theorem w541291 {F : Type} [Field F] [NumberField F] (x : F) (w : InfinitePlace F) :
    w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x _

theorem w476106 : w961999 := by
  intro d F _ _ hd x
  have w110546 : 1 ≤ d := hd ▸ Module.finrank_pos
  set H := max 1 (house (x : F)) with hH
  have w119855 : 1 ≤ H := le_max_left _ _
  have w708344 : house (x : F) ≤ H := le_max_right _ _
  have w152520 : 0 < H := lt_of_lt_of_le one_pos w119855
  have hlh : v896959.w168457 x = Real.log H := rfl
  have key : ∀ w : InfinitePlace F, |(Algebra.norm ℤ x : ℝ)| ≤ w (x : F) * H ^ (d - 1) := by
    intro w
    refine (w946334 x w).trans ?_
    rw [hd]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (house_nonneg _) w708344 _) (by positivity)
  refine ⟨?_, ?_⟩
  · obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have hN : |(Algebra.norm ℤ x : ℝ)| ≤ H ^ d := by
      refine (key w).trans ?_
      have hw : w (x : F) ≤ H := (w541291 _ w).trans w708344
      calc w (x : F) * H ^ (d - 1) ≤ H * H ^ (d - 1) :=
            mul_le_mul_of_nonneg_right hw (by positivity)
        _ = H ^ d := by rw [← pow_succ']; congr 1; omega
    have hmax : max 1 |(Algebra.norm ℤ x : ℝ)| ≤ H ^ d := max_le (one_le_pow₀ w119855) hN
    unfold v023688
    rw [hlh, ← Real.log_pow]
    exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
  · intro hx w
    have hN1 : (1 : ℝ) ≤ |(Algebra.norm ℤ x : ℝ)| := by
      have w713276 : Algebra.norm ℤ x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
      exact_mod_cast Int.one_le_abs w713276
    have hw0 : 0 < w (x : F) := by
      rw [InfinitePlace.pos_iff]
      exact_mod_cast hx
    have h1 : 1 ≤ w (x : F) * H ^ (d - 1) := hN1.trans (key w)
    have w463900 : 0 ≤ Real.log (w (x : F)) + ((d - 1 : ℕ) : ℝ) * Real.log H := by
      rw [← Real.log_pow, ← Real.log_mul hw0.ne' (by positivity)]
      exact Real.log_nonneg h1
    rw [hlh]
    have hc : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub w110546, Nat.cast_one]
    rw [hc] at w463900
    linarith

end w439130.v447140.v804606
