module
public import P.M15497

namespace w387988

open w351061 UpperHalfPlane CongruenceSubgroup Complex
open scoped MatrixGroups ModularForm

private lemma w088499 {M : ℕ} {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ}
    (hf : w669086 f a) (τ : ℍ) :
    HasSum (fun n ↦ (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n) (f τ) := by
  have h1 : (1 : ℝ) ∈ (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  have : Fact (IsCusp OnePoint.infty (Gamma0 M : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos h1⟩
  convert ModularForm.hasSum_qExpansion f one_pos h1 τ using 2 with n
  rw [hf n]

private noncomputable def w631890 (p : ℕ) (hp : 0 < p) (i : ℕ) (τ : ℍ) : ℍ :=
  UpperHalfPlane.mk (((τ : ℂ) + i) / p) (by
    rw [Complex.div_natCast_im]
    simpa using div_pos τ.im_pos (Nat.cast_pos.mpr hp))

private lemma w226655 (p : ℕ) (hp : 0 < p) (i : ℕ) (τ : ℍ) :
    (w631890 p hp i τ : ℂ) = ((τ : ℂ) + i) / p := rfl

private lemma w360769 (p : ℕ) (hp : 0 < p) (i : ℕ) (τ : ℍ) :
    Function.Periodic.qParam 1 (w631890 p hp i τ) =
      exp (2 * Real.pi * Complex.I * τ / p) * exp (2 * Real.pi * Complex.I / p) ^ i := by
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add, w226655]
  congr 1
  push_cast
  field_simp

private lemma w050695 (p : ℕ) (hp : 0 < p) (τ : ℍ) (n : ℕ) :
    ∑ i ∈ Finset.range p, Function.Periodic.qParam 1 (w631890 p hp i τ) ^ n =
      if p ∣ n then p * Function.Periodic.qParam 1 τ ^ (n / p) else 0 := by
  have hζ : IsPrimitiveRoot (exp (2 * Real.pi * Complex.I / p)) p :=
    Complex.isPrimitiveRoot_exp p hp.ne'
  simp_rw [w360769, mul_pow, ← Finset.mul_sum, ← pow_mul, mul_comm _ n, pow_mul]
  split_ifs with hn
  · obtain ⟨m, rfl⟩ := hn
    have h1 : exp (2 * Real.pi * Complex.I / p) ^ (p * m) = 1 := by
      rw [pow_mul, hζ.pow_eq_one, one_pow]
    have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    rw [h1]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Nat.mul_div_cancel_left m hp]
    rw [mul_comm, Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 2
    field_simp
    push_cast
    ring
  · have w713276 : exp (2 * Real.pi * Complex.I / p) ^ n ≠ 1 :=
      fun h ↦ hn (hζ.pow_eq_one_iff_dvd n |>.mp h)
    rw [geom_sum_eq w713276, ← pow_mul, mul_comm n p, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
      zero_div, mul_zero]

private lemma w659585 {M : ℕ} {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ} (hf : w669086 f a)
    (p : ℕ) (hp : 0 < p) (e : ℤ) (he : ∀ n, a (p * n) = e * a n) (τ : ℍ) :
    ∑ i ∈ Finset.range p, f (w631890 p hp i τ) = p * e * f τ := by
  have hsum := hasSum_sum fun i (_ : i ∈ Finset.range p) ↦
    w088499 hf (w631890 p hp i τ)
  simp_rw [← Finset.mul_sum, w050695] at hsum
  have hinj : Function.Injective (fun m : ℕ ↦ p * m) := fun x y h ↦ Nat.eq_of_mul_eq_mul_left hp h
  rw [← hinj.hasSum_iff] at hsum
  · have h2 : HasSum (fun m ↦ (p * e : ℂ) * ((a m : ℂ) * Function.Periodic.qParam 1 τ ^ m))
        (p * e * f τ) := (w088499 hf τ).mul_left _
    refine hsum.unique (h2.congr_fun fun m ↦ ?_)
    simp only [Function.comp_apply, dvd_mul_right, ite_true, Nat.mul_div_cancel_left m hp, he]
    push_cast
    ring
  · intro n hn
    have : ¬ p ∣ n := fun ⟨m, hm⟩ ↦ hn ⟨m, hm.symm⟩
    simp [this]

private lemma w612265 (p m : ℕ) (τ : ℍ) : (p : ℂ) * m * τ + 1 ≠ 0 := by
  intro h
  have w588651 := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
    Complex.one_im, mul_zero, zero_mul, add_zero] at w588651
  have w795422 := congrArg Complex.re h
  rcases mul_eq_zero.mp w588651 with w527694 | w863614
  · simp [w527694] at w795422
  · exact τ.im_pos.ne' w863614

private def w409713 (p m i : ℕ) : SL(2, ℤ) :=
  ⟨!![1 + (i : ℤ) * p * m, -((i : ℤ) ^ 2 * m); (p : ℤ) ^ 2 * m, 1 - (i : ℤ) * p * m], by
    simp only [Matrix.det_fin_two_of]
    ring⟩

private lemma w001934 (p m i : ℕ) : w409713 p m i ∈ Gamma0 (p ^ 2 * m) := by
  have h : (((p ^ 2 * m : ℕ) : ℤ) : ZMod (p ^ 2 * m)) = 0 := by
    rw [Int.cast_natCast]
    exact ZMod.natCast_self _
  rw [Gamma0_mem]
  simpa [w409713] using h

private lemma w541918 (p m i : ℕ) (hp : 0 < p) (τ : ℍ) :
    w409713 p m i • w631890 p hp i τ =
      w631890 p hp i (w851535 (p * m) • τ) := by
  ext
  rw [coe_specialLinearGroup_apply, w226655, w226655,
    coe_specialLinearGroup_apply]
  simp only [w409713, w851535, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, algebraMap_int_eq, eq_intCast]
  push_cast
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hd := w612265 p m τ
  have h1 : (p : ℂ) ^ 2 * m * (((τ : ℂ) + i) / p) + (1 - i * p * m) = p * m * τ + 1 := by
    field_simp
    ring
  rw [h1]
  field_simp
  ring

private lemma w049311 (p m i : ℕ) (hp : 0 < p) (τ : ℍ) :
    denom (w409713 p m i) (w631890 p hp i τ) = denom (w851535 (p * m)) τ := by
  rw [ModularGroup.denom_apply, ModularGroup.denom_apply]
  simp [w409713, w851535, w226655]
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  field_simp
  ring

private lemma w164616 {p m : ℕ} (hp : 0 < p) {f : CuspForm (Gamma0 (p ^ 2 * m)) 2}
    {a : ℕ → ℤ} (hf : w669086 f a) {e : ℤ} (he0 : e ≠ 0) (he : ∀ n, a (p * n) = e * a n)
    (τ : ℍ) : f (w851535 (p * m) • τ) = denom (w851535 (p * m)) τ ^ (2 : ℤ) * f τ := by
  have w220495 : ∀ i, f (w631890 p hp i (w851535 (p * m) • τ)) =
      denom (w851535 (p * m)) τ ^ (2 : ℤ) * f (w631890 p hp i τ) := by
    intro i
    rw [← w541918 p m i hp τ,
      SlashInvariantForm.slash_action_eqn_SL'' f (w001934 p m i),
      w049311]
  have h := w659585 hf p hp e he (w851535 (p * m) • τ)
  simp_rw [w220495, ← Finset.mul_sum, w659585 hf p hp e he τ] at h
  have hpe : (p : ℂ) * e ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne') (Int.cast_ne_zero.mpr he0)
  apply mul_left_cancel₀ hpe
  rw [← h]
  ring

private def w179970 (f : ℍ → ℂ) : Subgroup SL(2, ℤ) where
  carrier := {γ | f ∣[(2 : ℤ)] γ = f}
  one_mem' := SlashAction.slash_one _ _
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_ofPred_eq] at hg hh ⊢
    rw [SlashAction.slash_mul, hg, hh]
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq] at hg ⊢
    conv_lhs => rw [← hg]
    rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]

private lemma w780135 {M : ℕ} (f : CuspForm (Gamma0 M) 2) :
    Gamma0 M ≤ w179970 f := by
  intro γ hγ
  change (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f
  ext τ
  rw [ModularForm.SL_slash_apply, SlashInvariantForm.slash_action_eqn_SL'' f hγ, mul_comm,
    ← mul_assoc, ← zpow_add₀ (denom_ne_zero _ τ)]
  simp

private lemma w652401 {p m : ℕ} (hp : 0 < p)
    {f : CuspForm (Gamma0 (p ^ 2 * m)) 2} {a : ℕ → ℤ} (hf : w669086 f a) {e : ℤ} (he0 : e ≠ 0)
    (he : ∀ n, a (p * n) = e * a n) : w851535 (p * m) ∈ w179970 f := by
  change (f : ℍ → ℂ) ∣[(2 : ℤ)] w851535 (p * m) = f
  ext τ
  rw [ModularForm.SL_slash_apply, w164616 hp hf he0 he, mul_comm, ← mul_assoc,
    ← zpow_add₀ (denom_ne_zero _ τ)]
  simp

public theorem w921641 : w050653 := by
  intro w855251 w265442 a M p e hp w464930 he0 he hsq
  obtain ⟨m, rfl⟩ := hsq
  obtain ⟨hM, ⟨f, hf⟩, w159613⟩ := w464930
  have hp0 := hp.pos
  have hm : m ≠ 0 := by
    rintro rfl
    simp at hM
  have w157548 : p ^ 2 * m / p = p * m := by
    rw [pow_two, mul_assoc, Nat.mul_div_cancel_left _ hp0]
  refine w159613 p hp (Dvd.intro (p * m) (by ring)) ?_
  rw [w157548]
  refine w855251 (p ^ 2 * m) (p * m) f a hM (Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hp.ne_zero hm))
    hf fun γ hγ ↦ ?_
  rw [← w265442 (p * m) p hp, show p * (p * m) = p ^ 2 * m by ring] at hγ
  exact sup_le (w780135 f)
    (Subgroup.zpowers_le.mpr (w652401 hp0 hf he0 he)) hγ

end w387988
