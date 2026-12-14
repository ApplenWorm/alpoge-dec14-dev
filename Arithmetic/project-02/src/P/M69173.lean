module
public import P.M33429

@[expose] public section

noncomputable section
namespace w387988.w607049
open NumberField Height Module MvPolynomial

namespace w618655

private lemma w566490 {F β : Type} [Field F] [Finite β] {x : β → F} (hx : x ≠ 0)
    (v : AbsoluteValue F ℝ) : 0 < ⨆ i, v (x i) := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  exact (v.pos hi₀).trans_le (Finite.le_ciSup_of_le i₀ le_rfl)

theorem w791818 {F β : Type} [Field F] [NumberField F] [Finite β]
    (x : β → F) : (fun w : FinitePlace F => Real.log (⨆ i, w.1 (x i))).HasFiniteSupport := by
  have hfin : (⋃ j : {j // x j ≠ 0}, (fun w : FinitePlace F => w.1 (x j)).mulSupport).Finite :=
    Set.finite_iUnion fun j => FinitePlace.hasFiniteMulSupport j.2
  refine hfin.subset fun w hw => ?_
  by_contra hout
  apply hw
  rcases isEmpty_or_nonempty β with hβ | hβ
  · simp only [Real.iSup_of_isEmpty, Real.log_zero]
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => w.1 (x i))
  change Real.log (⨆ i, w.1 (x i)) = 0
  rw [← hi]
  by_cases h0 : x i = 0
  · simp [h0]
  · have h1 : w.1 (x i) = 1 := by
      by_contra w713276
      exact hout (Set.mem_iUnion.mpr ⟨⟨i, h0⟩, w713276⟩)
    simp [h1]

theorem w354862 {F β : Type} [Field F] [NumberField F] [Finite β]
    {x : β → F} (hx : x ≠ 0) :
    logHeight x = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (⨆ i, w.1 (x i)) +
      ∑ᶠ w : FinitePlace F, Real.log (⨆ i, w.1 (x i)) := by
  have hpos := w566490 hx
  have hfin : 0 < ∏ᶠ w : FinitePlace F, ⨆ i, w.1 (x i) :=
    finprod_induction (0 < ·) one_pos (fun _ _ => mul_pos) fun w => hpos w.1
  have hinf : 0 < ∏ w : InfinitePlace F, (⨆ i, w.1 (x i)) ^ w.mult :=
    Finset.prod_pos fun w _ => pow_pos (hpos w.1) _
  have hh : mulHeight x = (∏ w : InfinitePlace F, (⨆ i, w.1 (x i)) ^ w.mult) *
      ∏ᶠ w : FinitePlace F, ⨆ i, w.1 (x i) := NumberField.mulHeight_eq hx
  rw [logHeight_eq_log_mulHeight, hh, Real.log_mul hinf.ne' hfin.ne',
    Real.log_prod fun w _ => (pow_pos (hpos w.1) _).ne',
    Real.log_finprod (f := fun w : FinitePlace F => ⨆ i, w.1 (x i)) fun w => hpos w.1]
  simp only [Real.log_pow]

private lemma w518546 {F : Type} [Field F] [NumberField F] {t : F} (ht : t ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w.1 t) +
      ∑ᶠ w : FinitePlace F, Real.log (w.1 t) = 0 := by
  have h := w354862 (x := fun _ : Unit => t) (Function.ne_iff.mpr ⟨(), ht⟩)
  simpa only [logHeight_eq_zero_of_subsingleton, ciSup_const, eq_comm] using h

theorem w592891 {F : Type} [Field F] [NumberField F] {β ι : Type} [Finite β]
    [Finite ι] (x : β → F) (γ : ι → F) (t : F) (hx : x ≠ 0) (hγ : γ ≠ 0) (ht : t ≠ 0) (a a' b : ℝ)
    (Y c : AbsoluteValue F ℝ → ℝ)
    (hloc : ∀ v : AbsoluteValue F ℝ,
      a * Real.log (⨆ i, v (x i)) + a' * Real.log (⨆ i, v (γ i)) + b * Real.log (v t) ≤ Y v + c v)
    (hY : (Function.support fun w : FinitePlace F => Y w.1).Finite)
    (hc : (Function.support fun w : FinitePlace F => c w.1).Finite) :
    a * logHeight x + a' * logHeight γ ≤
      ∑ w : InfinitePlace F, w.mult * (Y w.1 + c w.1) +
        ∑ᶠ w : FinitePlace F, (Y w.1 + c w.1) := by
  set w090731 : AbsoluteValue F ℝ → ℝ := fun v => Real.log (⨆ i, v (x i))
  set w064789 : AbsoluteValue F ℝ → ℝ := fun v => Real.log (⨆ i, v (γ i))
  set w063906 : AbsoluteValue F ℝ → ℝ := fun v => Real.log (v t) with w154330
  have w433045 : (fun w : FinitePlace F => a * w090731 w.1).HasFiniteSupport :=
    (w791818 x).subset fun w hw => right_ne_zero_of_mul hw
  have w843945 : (fun w : FinitePlace F => a' * w064789 w.1).HasFiniteSupport :=
    (w791818 γ).subset fun w hw => right_ne_zero_of_mul hw
  have w436747 : (fun w : FinitePlace F => b * w063906 w.1).HasFiniteSupport := by
    refine (FinitePlace.hasFiniteMulSupport ht).subset fun w hw h1 => hw ?_
    simp only [w154330, ← FinitePlace.coe_apply, h1, Real.log_one, mul_zero]
  have w075904 : (fun w : FinitePlace F => a * w090731 w.1 + a' * w064789 w.1).HasFiniteSupport :=
    (w433045.union w843945).subset (Function.support_add _ _)
  have w734583 :
      (fun w : FinitePlace F => a * w090731 w.1 + a' * w064789 w.1 + b * w063906 w.1).HasFiniteSupport :=
    (w075904.union w436747).subset (Function.support_add _ _)
  have w325357 : (fun w : FinitePlace F => Y w.1 + c w.1).HasFiniteSupport :=
    (hY.union hc).subset (Function.support_add _ _)
  have w208255 : ∑ᶠ w : FinitePlace F, (a * w090731 w.1 + a' * w064789 w.1 + b * w063906 w.1) =
      a * ∑ᶠ w : FinitePlace F, w090731 w.1 + a' * ∑ᶠ w : FinitePlace F, w064789 w.1 +
        b * ∑ᶠ w : FinitePlace F, w063906 w.1 := by
    rw [finsum_add_distrib w075904 w436747, finsum_add_distrib w433045 w843945, mul_finsum, mul_finsum,
      mul_finsum]
  have w416581 :
      ∑ w : InfinitePlace F, (w.mult : ℝ) * (a * w090731 w.1 + a' * w064789 w.1 + b * w063906 w.1) =
      a * ∑ w : InfinitePlace F, (w.mult : ℝ) * w090731 w.1 +
        a' * ∑ w : InfinitePlace F, (w.mult : ℝ) * w064789 w.1 +
          b * ∑ w : InfinitePlace F, (w.mult : ℝ) * w063906 w.1 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  have w728137 := w518546 (F := F) ht
  have key : a * logHeight x + a' * logHeight γ =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * (a * w090731 w.1 + a' * w064789 w.1 + b * w063906 w.1) +
        ∑ᶠ w : FinitePlace F, (a * w090731 w.1 + a' * w064789 w.1 + b * w063906 w.1) := by
    rw [w354862 hx, w354862 hγ]
    linear_combination (-b) * w728137 - w416581 - w208255
  rw [key]
  refine add_le_add (Finset.sum_le_sum fun w _ => ?_)
    (finsum_le_finsum w734583 w325357 fun w => hloc w.1)
  exact mul_le_mul_of_nonneg_left (hloc w.1) (Nat.cast_nonneg _)

end w618655

end w387988.w607049
