module
public import P.M60333

@[expose] public section

noncomputable section
namespace w439130.V.w874488
open w351061 NumberField IsDedekindDomain Real Module MvPolynomial

variable {F : Type} [Field F] [NumberField F]

private theorem w163429 (w : FinitePlace F) (x : F) : 0 ≤ w x := by
  conv_rhs => rw [← FinitePlace.mk_maximalIdeal w]
  rw [FinitePlace.mk_apply]
  exact norm_nonneg _

private theorem w425134 (v : HeightOneSpectrum (𝓞 F)) (c : F) (d : ℕ) :
    FinitePlace.mk v c ^ d = FinitePlace.mk v (c ^ d) := by
  rw [FinitePlace.mk_apply, FinitePlace.mk_apply, map_pow, norm_pow]

private theorem w313381 (v : HeightOneSpectrum (𝓞 F)) (a c : F) :
    FinitePlace.mk v a < FinitePlace.mk v c ↔ v.valuation F a < v.valuation F c := by
  have hN : (1 : NNReal) < Ideal.absNorm v.asIdeal := by
    have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
    have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
    exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal)
  rw [FinitePlace.mk_apply, FinitePlace.mk_apply, FinitePlace.norm_embedding', FinitePlace.norm_embedding',
    NNReal.coe_lt_coe]
  exact (WithZeroMulInt.toNNReal_strictMono hN).lt_iff_lt

theorem w062342 (P : Pair) (y : Fin (P.M + 1) → F) (v : HeightOneSpectrum (𝓞 F)) :
    w621167 P y (FinitePlace.mk v) ↔
      ∀ j, ∃ b, v.valuation F (aeval y (P.g j)) < v.valuation F (y b) ^ P.deg j := by
  unfold w621167
  refine forall_congr' fun j => exists_congr fun b => ?_
  rw [w425134, w313381, map_pow]

theorem w611747 (P : Pair) (y : Fin (P.M + 1) → F) :
    P.w372658 y = (∑ᶠ (w) (_ : w621167 P y w), w370835 w) / finrank ℚ F := by
  let e : FinitePlace F ≃ HeightOneSpectrum (𝓞 F) :=
    ⟨FinitePlace.maximalIdeal, FinitePlace.mk, FinitePlace.mk_maximalIdeal, FinitePlace.maximalIdeal_mk⟩
  unfold Pair.w372658
  congr 1
  rw [← finsum_comp_equiv e]
  refine finsum_congr fun w => ?_
  have hw : FinitePlace.mk (e w) = w := FinitePlace.mk_maximalIdeal w
  have hm := w062342 P y (e w)
  rw [hw] at hm
  simp only [← hm]
  rfl

theorem w745265 (P : Pair) (y : Fin (P.M + 1) → F) (h : ∃ j, aeval y (P.g j) ≠ 0) :
    {w : FinitePlace F | w621167 P y w}.Finite := by
  obtain ⟨j, hj⟩ := h
  have hy : ∀ b, {w : FinitePlace F | 1 < w (y b)}.Finite := by
    intro b
    by_cases hb : y b = 0
    · refine Set.finite_empty.subset fun w hw => ?_
      have hlt : (1 : ℝ) < w (y b) := hw
      rw [hb, map_zero] at hlt
      exact absurd hlt (by norm_num)
    · exact (FinitePlace.hasFiniteMulSupport hb).subset fun w hw => ne_of_gt hw
  refine ((FinitePlace.hasFiniteMulSupport hj).union (Set.finite_iUnion hy)).subset fun w hw => ?_
  have w562577 : w621167 P y w := hw
  by_contra hn
  simp only [Set.mem_union, Function.mem_mulSupport, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
    not_lt, not_not] at hn
  obtain ⟨b, hb⟩ := w562577 j
  rw [hn.1] at hb
  exact hb.not_ge (pow_le_one₀ (w163429 w (y b)) (hn.2 b))

theorem w184405 : w919304 := by
  intro P F _ _ y
  refine ⟨w611747 P y, ?_, w745265 P y⟩
  rw [w611747]
  refine div_nonneg (finsum_nonneg fun w => finsum_nonneg fun _ => ?_) (Nat.cast_nonneg _)
  unfold w370835
  exact Real.log_natCast_nonneg _

end w439130.V.w874488
