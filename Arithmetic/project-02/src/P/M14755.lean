import P.M26794

noncomputable section

namespace w439130.w893729.v010040

open Module NumberField w848704
open scoped Classical

namespace w178147

variable {F : Type} [Field F] [NumberField F]

lemma v171196 (l : FinitePlace F) (x y : F) :
    l x ≤ l y ↔ l.maximalIdeal.valuation F x ≤ l.maximalIdeal.valuation F y := by
  rw [← FinitePlace.norm_embedding_eq, ← FinitePlace.norm_embedding_eq,
    FinitePlace.norm_embedding', FinitePlace.norm_embedding', NNReal.coe_le_coe]
  refine (WithZeroMulInt.toNNReal_strictMono ?_).le_iff_le
  exact NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _

lemma v815630 (l : FinitePlace F) (x : 𝓞 F) : l (x : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one (K := F) (v := l.maximalIdeal) x

lemma w593236 (l : FinitePlace F) (t : F) (ht : l t ≤ 1) (Q : ℕ) (hQ : Q ≠ 0) :
    ∃ a : 𝓞 F, l ((a : F) - t) ≤ l (Q : F) := by
  have w573381 : l.maximalIdeal.valuation F t ≤ 1 := by
    have := (v171196 l t 1).1 (by simpa using ht)
    simpa using this
  have hQ' : l.maximalIdeal.valuation F (Q : F) ≠ 0 := by
    simp [hQ]
  obtain ⟨a, ha⟩ := l.maximalIdeal.exists_valuation_sub_lt_of_integer (K := F) w573381
    (Units.mk0 _ hQ')
  exact ⟨a, (v171196 l _ _).2 (le_of_lt (by simpa using ha))⟩

lemma w123075 (S : Finset (FinitePlace F)) (a : FinitePlace F → 𝓞 F) (Q : ℕ) (hQ : Q ≠ 0) :
    ∃ z : 𝓞 F, ∀ l ∈ S, l ((z : F) - a l) ≤ l (Q : F) := by
  have w307765 : (Q : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.2 hQ
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S)
    (fun l => l.maximalIdeal.asIdeal)
    (fun l => multiplicity l.maximalIdeal.asIdeal (Ideal.span {(Q : 𝓞 F)}))
    (fun l _ => l.maximalIdeal.prime)
    (fun i _ j _ hij h => hij (FinitePlace.maximalIdeal_injective
      (IsDedekindDomain.HeightOneSpectrum.ext h)))
    (fun i => a i)
  refine ⟨y, fun l hl => ?_⟩
  have h1 := (l.maximalIdeal.intValuation_le_pow_iff_mem _ _).2 (hy l hl)
  rw [← l.maximalIdeal.intValuation_eq_exp_neg_multiplicity w307765] at h1
  rw [v171196, show (Q : F) = algebraMap (𝓞 F) F (Q : 𝓞 F) by simp,
    RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, ← map_sub,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  exact h1

lemma w431843 : 0 ≤ v341924 F := by
  unfold v341924
  apply Real.log_nonneg
  have := Int.one_le_abs (NumberField.discr_ne_zero F)
  rw [← Int.cast_abs]
  exact_mod_cast this

end w178147

theorem w178147 : w622455 := by
  intro hSB d
  obtain ⟨C, hC⟩ := hSB d
  refine ⟨C + d, fun F _ _ hd S t Q hQ ht => ?_⟩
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

end w439130.w893729.v010040
