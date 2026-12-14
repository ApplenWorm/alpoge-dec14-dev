import P.M64888
import P.M31337
import P.M14755

noncomputable section

namespace w439130.w618655.w919319

open w893729 w893729.v010040 Module NumberField w848704
open scoped Classical

theorem w435796 : w038530 := by
  refine ⟨fun d => ((d : ℝ) + 2) ^ 2, by fun_prop, fun d => ⟨((d : ℝ) + 2) ^ 2, rfl, ?_⟩⟩
  intro F _ _ hd
  obtain ⟨a, ha, hb⟩ := w527944.w211147 F d hd
  have hint : IsIntegral ℚ (a : F) := (a.isIntegral_coe).tower_top
  have hadj : Algebra.adjoin ℚ {(a : F)} = ⊤ :=
    (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic hint.isAlgebraic).mp ha
  let pb := PowerBasis.ofAdjoinEqTop hint hadj
  refine ⟨pb.basis.reindex (finCongr pb.finrank.symm), fun i => ?_⟩
  have w200934 : pb.basis.reindex (finCongr pb.finrank.symm) i = (a : F) ^ (i : ℕ) := by
    rw [Basis.reindex_apply, PowerBasis.coe_basis]
    simp [pb]
    rfl
  rw [w200934]
  refine ⟨a.isIntegral_coe.pow _, fun v => ?_⟩
  have hD1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have w760782 : 0 ≤ v341924 F := Real.log_nonneg hD1
  have w537358 : (1 : ℝ) ≤ Real.sqrt |(discr F : ℝ)| * 2 ^ d + 2 := by
    have := Real.sqrt_nonneg |(discr F : ℝ)|; have : (0 : ℝ) ≤ 2 ^ d := by positivity
    nlinarith
  have hi : (i : ℕ) ≤ d := (i.isLt.le.trans hd)
  rw [map_pow]
  calc v (a : F) ^ (i : ℕ) ≤ (Real.sqrt |(discr F : ℝ)| * 2 ^ d + 2) ^ (i : ℕ) := by
        gcongr; exact hb v
    _ ≤ (Real.sqrt |(discr F : ℝ)| * 2 ^ d + 2) ^ d := pow_le_pow_right₀ w537358 hi
    _ ≤ Real.exp ((d + 2) * (v341924 F + 1)) ^ d :=
        pow_le_pow_left₀ (by positivity) (w527944.w014367 F d) d
    _ = Real.exp (d * ((d + 2) * (v341924 F + 1))) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp (((d : ℝ) + 2) ^ 2 * (v341924 F + 1)) := by
        refine Real.exp_le_exp.mpr ?_
        have h0 : (0 : ℝ) ≤ d := by positivity
        have h1 : (0 : ℝ) ≤ v341924 F + 1 := by linarith
        nlinarith [mul_nonneg (mul_nonneg h0 h0) h1, mul_nonneg h0 h1]

theorem w904460 : w955983 := by
  obtain ⟨c₀, w525304, hSB⟩ := w435796
  refine ⟨fun d => c₀ d + d, by fun_prop, fun d => ?_⟩
  obtain ⟨C, w190810, hC⟩ := hSB d
  refine ⟨C + d, by rw [w190810], fun F _ _ hd S t Q hQ ht => ?_⟩
  obtain ⟨ω, hω⟩ := hC F hd
  have hloc : ∀ l ∈ S, ∃ a : 𝓞 F, l ((a : F) - t l) ≤ l (Q : F) := fun l hl =>
    w178147.w593236 l (t l) (ht l hl) Q hQ
  choose! a ha using hloc
  obtain ⟨z0, w333658⟩ := w178147.w123075 S a Q hQ
  set c := ω.repr (z0 : F) with hc
  set m : Fin (finrank ℚ F) → ℤ := fun i => ⌊c i / Q⌋ with hm
  have hwi : IsIntegral ℤ (∑ i, (m i : F) * ω i) := by
    refine IsIntegral.sum _ fun i _ => IsIntegral.mul ?_ (hω i).1
    simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ F (m i)))
  set W : 𝓞 F := ⟨_, hwi⟩ with hW
  have w143720 : (W : F) = ∑ i, (m i : F) * ω i := rfl
  have hz : (((z0 - (Q : 𝓞 F) * W : 𝓞 F)) : F) = (z0 : F) - (Q : F) * W := by push_cast; rfl
  refine ⟨(z0 : F) - (Q : F) * W, ?_, ?_, ?_⟩
  · intro l
    rw [← hz]
    exact w178147.v815630 l _
  · intro l hl
    have e : (z0 : F) - (Q : F) * W - t l =
        ((z0 : F) - a l + ((a l : F) - t l)) + -((Q : F) * W) := by
      ring
    rw [e]
    refine (FinitePlace.add_le l _ _).trans (max_le ?_ ?_)
    · exact (FinitePlace.add_le l _ _).trans (max_le (w333658 l hl) (ha l hl))
    · rw [map_neg_eq_map, map_mul]
      exact mul_le_of_le_one_right (apply_nonneg l _) (w178147.v815630 l W)
  · intro v
    have hQF : (Q : F) ≠ 0 := Nat.cast_ne_zero.2 hQ
    have hQq : (0 : ℚ) < Q := by exact_mod_cast Nat.pos_of_ne_zero hQ
    have hrep : (z0 : F) - (Q : F) * W =
        ∑ i, ((Q : ℚ) * Int.fract (c i / Q)) • ω i := by
      have hs := ω.sum_repr (z0 : F)
      rw [w143720]
      conv_lhs => rw [← hs]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Rat.smul_def, Rat.smul_def, Int.fract]
      have : ((Q : ℚ) * (c i / Q - ⌊c i / Q⌋) : ℚ) = c i - Q * ⌊c i / Q⌋ := by
        field_simp
      rw [this]
      push_cast
      ring
    rw [hrep]
    have hr : ∀ i, ‖(Q : ℚ) * Int.fract (c i / Q)‖ ≤ (Q : ℝ) := by
      intro i
      have h0 := Int.fract_nonneg (c i / Q)
      have h1 := Int.fract_lt_one (c i / Q)
      have hq : |(Q : ℚ) * Int.fract (c i / Q)| ≤ Q := by
        rw [abs_of_nonneg (mul_nonneg hQq.le h0)]
        nlinarith
      have : ‖(Q : ℚ) * Int.fract (c i / Q)‖ =
          (( |(Q : ℚ) * Int.fract (c i / Q)| : ℚ) : ℝ) := by
        rw [Rat.cast_abs]
        rfl
      rw [this]
      exact_mod_cast hq
    have w760782 := w178147.w431843 (F := F)
    have hn : (finrank ℚ F : ℝ) ≤ Real.exp (d * (v341924 F + 1)) := by
      have h1 : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
      have h2 : (d : ℝ) ≤ d * (v341924 F + 1) := by
        nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
      linarith [Real.add_one_le_exp (d * (v341924 F + 1))]
    calc v (∑ i, ((Q : ℚ) * Int.fract (c i / Q)) • ω i)
        ≤ ∑ i, v (((Q : ℚ) * Int.fract (c i / Q)) • ω i) := AbsoluteValue.sum_le v.1 _ _
      _ ≤ ∑ _i : Fin (finrank ℚ F), (Q : ℝ) * Real.exp (C * (v341924 F + 1)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Rat.smul_def, map_mul, InfinitePlace.map_ratCast]
        exact mul_le_mul (hr i) ((hω i).2 v) (apply_nonneg v _) (Nat.cast_nonneg _)
      _ = (finrank ℚ F : ℝ) * ((Q : ℝ) * Real.exp (C * (v341924 F + 1))) := by simp
      _ ≤ Real.exp (d * (v341924 F + 1)) * ((Q : ℝ) * Real.exp (C * (v341924 F + 1))) :=
        mul_le_mul_of_nonneg_right hn (by positivity)
      _ = Q * Real.exp ((C + d) * (v341924 F + 1)) := by
        rw [add_mul, Real.exp_add]
        ring

end w439130.w618655.w919319
