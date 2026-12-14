module

public import P.M44771
public import P.M21322

@[expose] public section

open scoped BigOperators ENNReal
noncomputable section
namespace w357961
namespace w529903
open v746865 v747052.Sub Matrix
variable {A : v746865} (d : v622112 A) {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
  {S₀ : A.M.Sub ι} {S' : A.M.Sub ι'} {t : Matrix Unit ι ℚ} {U U' : A.M.Sub Unit}

theorem w481599 (h₀ : A.v968609 S₀) (hU : A.v968609 U) : A.v968609 (S₀ ⊓ U.v663963 t) := w067405 h₀ (w258868 t hU)

theorem w718514 (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (U : A.M.Sub Unit) : (S₀ ⊓ U.v663963 t).map t = U := by
  rw [w394889, ht, top_inf_eq]

theorem w760739 (h₀ : A.v968609 S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU : A.v968609 U) {q : ℚ} (hq : 0 < q)
    (hn : w027489 t q) : |d.w592511 S₀ t U - (d.w921249 S₀ t - d.w921249 (w550236 S₀ U) (fromCols t (q • 1)) +
      w322504.w553964 U * Real.log q)| ≤ 3 * w894435 (2 * Fintype.card ι + 1) := by
  classical
  set K := w550236 S₀ U ⊓ v747052.Sub.v663963 (fromCols t (q • (1 : Matrix Unit Unit ℚ))) ⊥ with w423438
  have hK : A.v968609 K := w201508 (w999643 h₀ hU) _
  have hq' : (0 : ℝ) < q := Rat.cast_pos.2 hq
  have w356766 : ∀ {x}, x ∈ K.1 ↔ ((fun i => x (.inl i)) ∈ S₀.1 ∧ (fun k => x (.inr k)) ∈ U.1) ∧
      v089970 A.M.W t (fun i => x (.inl i)) = -q • fun k => x (.inr k) := by
    intro x
    simp only [w423438, v695908, w509559, v205885, v860310, w015096, w744018, v834731, neg_smul,
      eq_neg_iff_add_eq_zero]
  have fst : K.map (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι Unit ℚ)) ≤ S₀ ⊓ U.v663963 t := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨⟨ha, hu⟩, e⟩ := w356766.1 hx
    rw [w015096, v834731, w237600, add_zero]
    exact ⟨ha, v205885.2 (e ▸ U.1.smul_mem _ hu)⟩
  have graph : (S₀ ⊓ U.v663963 t).map (fromRows (1 : Matrix ι ι ℚ) ((-q)⁻¹ • t)) ≤ K := by
    rintro _ ⟨a, ha, rfl⟩
    rw [w668979, v834731, w744018]
    refine w356766.2 ⟨⟨ha.1, U.1.smul_mem _ ha.2⟩, ?_⟩
    exact (smul_inv_smul₀ (neg_ne_zero.2 hq.ne') (v089970 A.M.W t a)).symm
  have e₁ : fromCols t (0 : Matrix Unit Unit ℚ) = t * fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι Unit ℚ) := by
    rw [mul_fromCols, Matrix.mul_one, Matrix.mul_zero]
  have e₂ : t = fromCols t (0 : Matrix Unit Unit ℚ) * fromRows (1 : Matrix ι ι ℚ) ((-q)⁻¹ • t) := by
    rw [fromCols_mul_fromRows, Matrix.mul_one, Matrix.zero_mul, add_zero]
  have image : K.map (fromCols t (0 : Matrix Unit Unit ℚ)) = (S₀ ⊓ U.v663963 t).map t := by
    refine le_antisymm ?_ ?_
    · rw [e₁, ← v747052.Sub.v708928]; exact v146988 t fst
    · exact (congrArg (v747052.Sub.map · _) e₂).trans_le ((v747052.Sub.v708928 _ _ _).symm.trans_le (v146988 _ graph))
  have up := v454453 d (w481599 h₀ hU) hK one_pos
    (show w027489 (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι Unit ℚ)) 1 by
      rintro k (i | i)
      exacts [w999214 k i, w615834 k i])
    fst (by rw [← e₁, sub_self, v306500]; exact le_top) image
  have down := v454453 d hK (w481599 h₀ hU) one_pos
    (show w027489 (fromRows (1 : Matrix ι ι ℚ) ((-q)⁻¹ • t)) 1 by
      rintro (k | k) i
      · exact w999214 k i
      · refine w938415 (w504825 hn _) (le_of_eq ?_) k i
        rw [Rat.cast_inv, abs_inv, Rat.cast_neg, abs_neg, abs_of_pos hq', inv_mul_cancel₀ hq'.ne'])
    graph (by rw [← e₂, sub_self, v306500]; exact le_top) image.symm
  have agree : K ≤ v747052.Sub.v663963 (fromCols t 0 - (-q) • fromCols (0 : Matrix Unit ι ℚ) 1) ⊥ := fun x hx => by
    rw [v205885, v860310, w234840, w744018, w015096, w015096, w237600, w237600, v834731, add_zero,
      zero_add, (w356766.1 hx).2, sub_self]
  have snd : K.map (fromCols (0 : Matrix Unit ι ℚ) 1) = U := by
    rw [← w583701 (neg_ne_zero.2 hq.ne').isUnit, ← w718514 ht U, ← image]
    refine w998530 fun y => exists_congr fun x => and_congr_right fun hx => ?_
    have := v860310.1 (v205885.1 (agree hx))
    rw [w234840, sub_eq_zero] at this
    rw [this]
  have scale := d.w732075 hK agree
  have plus := d.w367085 h₀ hU t (q • 1) (ht ▸ le_top)
  rw [d.w372065 hK _ (neg_ne_zero.2 hq.ne'), snd, Rat.cast_neg, abs_neg, abs_of_pos hq'] at scale
  rw [Real.log_one, mul_zero, add_zero, Fintype.card_sum, Fintype.card_unit] at up down
  rw [← add_assoc, ← two_mul] at up
  rw [add_right_comm (Fintype.card ι), ← two_mul] at down
  rw [v622112.w592511, abs_le, plus]
  constructor <;> linarith

theorem w418309 (h₀ : A.v968609 S₀) (hS' : A.v968609 S') {t' : Matrix Unit ι' ℚ} {g : Matrix ι ι' ℚ} {q : ℚ} (hq : q ≠ 0)
    (hg : w027489 g 1) (h₁ : (S'.map g : A.M.Sub ι) ≤ S₀) (h₂ : S' ≤ v747052.Sub.v663963 (t' - q • (t * g)) ⊥) :
    d.w921249 S' t' ≤ d.w592511 S₀ t (S'.map t') + w322504.w553964 (M := A.M) (S'.map t') * Real.log |(q : ℝ)| +
      3 * w894435 (Fintype.card ι + Fintype.card ι') := by
  have image : (S'.map g).map t = S'.map t' := by
    rw [v747052.Sub.v708928, ← w583701 hq.isUnit]
    refine w998530 fun y => exists_congr fun x => and_congr_right fun hx => ?_
    have := v860310.1 (v205885.1 (h₂ hx))
    rw [w234840, sub_eq_zero] at this
    rw [this]
  have le : S'.map g ≤ S₀ ⊓ (S'.map t').v663963 t := le_inf h₁ (v750146.1 image.le)
  have image' : (S₀ ⊓ (S'.map t').v663963 t).map t = S'.map t' :=
    le_antisymm (v750146.2 inf_le_right) (image.ge.trans (v146988 t le))
  have hX := w481599 (t := t) h₀ (w807091 t' hS')
  have := v454453 d hX hS' (t := q • t) (t' := t') one_pos hg le (by rwa [Matrix.smul_mul])
    (by rw [w583701 hq.isUnit, image'])
  rwa [d.w372065 hX t hq, image', Real.log_one, mul_zero, add_zero] at this

theorem w308687 [DecidableEq ι] (ℓ : Nat.Primes) (X X' : A.M.Sub ι) :
    A.w546686 ℓ (fromCols (1 : Matrix ι ι ℤ) 1) (w550236 X X') =
      (A.pl ℓ).T.rel (A.w199037 ℓ (X ⊔ X')) (A.w199037 ℓ X ⊔ A.w199037 ℓ X') := by
  have cast : w837720 ℚ (fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) = fromCols 1 1 := by
    ext k (i | i) <;> simp [one_apply]
  rw [w546686, cast, A.w789482, w182493, w182493, v747052.Sub.v117787, v747052.Sub.v117787, v747052.Sub.v117787,
    v747052.Sub.v117787]

theorem w960852 [DecidableEq ι] [DecidableEq κ] (ℓ : Nat.Primes) (s : Matrix κ ι ℤ) {X X' : A.M.Sub ι}
    (h : w373349 s (X ⊓ X') = w373349 s X ⊓ w373349 s X') :
    A.w546686 ℓ s X + A.w546686 ℓ s X' + A.w546686 ℓ (fromCols (1 : Matrix κ κ ℤ) 1) (w550236 (w373349 s X) (w373349 s X')) ≤
      A.w546686 ℓ s (X ⊔ X') + A.w546686 ℓ s (X ⊓ X') + A.w546686 ℓ (fromCols (1 : Matrix ι ι ℤ) 1) (w550236 X X') := by
  set T := (A.pl ℓ).T.tow924590
  have w391512 := T.w680505 (A.w536965 ℓ s X) (A.w536965 ℓ s X')
  have meet : T.rel (A.w199037 ℓ (w373349 s X) ⊓ A.w199037 ℓ (w373349 s X')) ((A.w199037 ℓ X).map s ⊓ (A.w199037 ℓ X').map s) ≤
      A.w546686 ℓ s (X ⊓ X') := by
    rw [← w569206, ← h, w546686, w569206 ℓ X X']
    exact T.w895721 _ (v101918 _ _ _)
  have join : T.rel (A.w199037 ℓ (w373349 s X ⊔ w373349 s X')) (A.w199037 ℓ (w373349 s X) ⊔ A.w199037 ℓ (w373349 s X')) +
      T.rel (A.w199037 ℓ (w373349 s X) ⊔ A.w199037 ℓ (w373349 s X')) ((A.w199037 ℓ X).map s ⊔ (A.w199037 ℓ X').map s) ≤
      A.w546686 ℓ s (X ⊔ X') + T.rel (A.w199037 ℓ (X ⊔ X')) (A.w199037 ℓ X ⊔ A.w199037 ℓ X') := by
    rw [← T.rel_add (sup_le_sup (A.w536965 ℓ s X) (A.w536965 ℓ s X'))
      (sup_le ((A.w199037 ℓ).mono le_sup_left) ((A.w199037 ℓ).mono le_sup_right)), ← v747052.Sub.v732127, ← v747052.Sub.v732127]
    exact (T.w668624 _ ((A.w199037 ℓ (X ⊔ X')).map s) _).trans (add_le_add_right (T.w112482 _ _ _) _)
  rw [w308687, w308687, show A.w546686 ℓ s X + A.w546686 ℓ s X' = _ from w391512, add_right_comm,
    add_right_comm (A.w546686 _ _ _)]
  exact add_le_add ((add_comm _ _).trans_le join) meet

include d in
theorem w027310 [DecidableEq ι] [DecidableEq κ] (s : Matrix κ ι ℤ) {X X' : A.M.Sub ι} (hX : A.v968609 X)
    (hX' : A.v968609 X') (h : w373349 s (X ⊓ X') = w373349 s X ⊓ w373349 s X') :
    A.v918804 s X + A.v918804 s X' + ∑' ℓ : Nat.Primes, Real.log ℓ * A.w640768 ℓ (w373349 s X) (w373349 s X') ≤
      A.v918804 s (X ⊔ X') + A.v918804 s (X ⊓ X') + ∑' ℓ : Nat.Primes, Real.log ℓ * A.w640768 ℓ X X' := by
  have sum : A.w752167 s X + A.w752167 s X' + A.w752167 (fromCols (1 : Matrix κ κ ℤ) 1) (w550236 (w373349 s X) (w373349 s X')) ≤
      A.w752167 s (X ⊔ X') + A.w752167 s (X ⊓ X') + A.w752167 (fromCols (1 : Matrix ι ι ℤ) 1) (w550236 X X') := by
    simp only [w752167, ← ENNReal.tsum_add, ← mul_add]
    exact ENNReal.tsum_le_tsum fun ℓ => mul_le_mul_right (w960852 ℓ s h) _
  have f₁ := d.summable s X hX
  have f₂ := d.summable s X' hX'
  have f₃ := d.summable (fromCols (1 : Matrix κ κ ℤ) 1) _
    (w999643 (w807091 (w837720 ℚ s) hX) (w807091 (w837720 ℚ s) hX'))
  have f₄ := d.summable s _ (w842092 hX hX')
  have f₅ := d.summable s _ (w067405 hX hX')
  have f₆ := d.summable (fromCols (1 : Matrix ι ι ℤ) 1) _ (w999643 hX hX')
  have := ENNReal.toReal_mono (by finiteness) sum
  rw [ENNReal.toReal_add (by finiteness) f₃, ENNReal.toReal_add f₁ f₂, ENNReal.toReal_add (by finiteness) f₆,
    ENNReal.toReal_add f₄ f₅, ← w604224 f₁, ← w604224 f₂, ← w604224 f₃, ← w604224 f₄, ← w604224 f₅, ← w604224 f₆] at this
  simpa only [w241798, v918804] using this

theorem w597716 (t : Matrix κ ι ℚ) (X : A.M.Sub ι) : w373349 (w394675 t) X = X.map t := by
  rw [w373349, w841073, w583701 (IsUnit.mk0 _ (by exact_mod_cast (w270838 t).ne'))]

theorem w096691 (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (U : A.M.Sub Unit) :
    d.w592511 S₀ t U + d.deg U = d.deg (S₀ ⊓ U.v663963 t) - d.deg (S₀ ⊓ v747052.Sub.v663963 t ⊥) +
      A.v918804 (w394675 t) (S₀ ⊓ U.v663963 t) - w322504.w553964 U * Real.log (w997575 t) := by
  have w441061 : v569334 (w394675 t) (S₀ ⊓ U.v663963 t) = S₀ ⊓ v747052.Sub.v663963 t ⊥ := by
    rw [v569334, w841073, w956577 (IsUnit.mk0 _ (by exact_mod_cast (w270838 t).ne')), inf_assoc,
      ← v747052.Sub.v584414, inf_bot_eq]
  rw [v622112.w592511, v622112.w921249, v622112.w907786, w441061, w597716, w718514 ht]
  ring

theorem w884396 (h₀ : A.v968609 S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU : A.v968609 U) (hU' : A.v968609 U') :
    (d.w592511 S₀ t U + d.deg U) + (d.w592511 S₀ t U' + d.deg U') + ∑' ℓ : Nat.Primes, Real.log ℓ * A.w640768 ℓ U U' -
      4 * Fintype.card ι ≤ (d.w592511 S₀ t (U ⊔ U') + d.deg (U ⊔ U')) + (d.w592511 S₀ t (U ⊓ U') + d.deg (U ⊓ U')) := by
  classical
  have meet : S₀ ⊓ (U ⊓ U').v663963 t = (S₀ ⊓ U.v663963 t) ⊓ (S₀ ⊓ U'.v663963 t) := by
    rw [v747052.Sub.v584414, inf_inf_distrib_left]
  have join : S₀ ⊓ (U ⊔ U').v663963 t = (S₀ ⊓ U.v663963 t) ⊔ (S₀ ⊓ U'.v663963 t) := by
    have hle : (S₀ ⊓ U.v663963 t) ⊔ (S₀ ⊓ U'.v663963 t) ≤ S₀ := sup_le inf_le_left inf_le_left
    have hK : v747052.Sub.v663963 t ⊥ ⊓ S₀ ≤ (S₀ ⊓ U.v663963 t) ⊔ (S₀ ⊓ U'.v663963 t) :=
      le_sup_of_le_left (le_inf inf_le_right (inf_le_of_left_le (v698166 t bot_le)))
    conv_lhs => rw [← w718514 ht U, ← w718514 ht U', ← v747052.Sub.v732127, v747052.Sub.v466605, inf_comm,
      sup_inf_assoc_of_le _ hle, sup_eq_left.2 hK]
  have w391512 := w027310 d (w394675 t) (w481599 (t := t) h₀ hU) (w481599 (t := t) h₀ hU')
    (by rw [← meet, w597716, w597716, w597716, w718514 ht, w718514 ht, w718514 ht])
  have sup := d.v281426 (w481599 (t := t) h₀ hU) (w481599 (t := t) h₀ hU')
  have w553964 := congrArg (· * Real.log (w997575 t)) (w322504.w863387 U U')
  rw [w597716, w597716, w718514 ht, w718514 ht] at w391512
  simp only [w096691 d ht, meet, join]
  linarith

end w529903
end w357961
