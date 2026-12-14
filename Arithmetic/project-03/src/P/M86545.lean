module

public import P.M65650

noncomputable section

namespace w439130.w611278

open NumberField IsDedekindDomain

private lemma w531132 {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma w557790 {ι : Type*} (t : ι → ℝ) (S : Finset ι) (hS : ∀ i ∉ S, t i = 0) :
    ((∑' i, ((t i : EReal)).toENNReal : ENNReal) : EReal) = ((∑ i ∈ S, max (t i) 0 : ℝ) : EReal) := by
  have h₁ : ∀ i, ((t i : EReal)).toENNReal = ENNReal.ofReal (max (t i) 0) := fun i => by
    rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
    rcases le_total (t i) 0 with h | h
    · simp [h, ENNReal.ofReal_of_nonpos]
    · simp [h]
  simp only [h₁]
  rw [tsum_eq_sum (s := S) (fun i hi => by simp [hS i hi]),
    ← ENNReal.ofReal_sum_of_nonneg (fun i _ => le_max_right _ _), EReal.coe_ennreal_ofReal,
    max_eq_left (Finset.sum_nonneg fun i _ => le_max_right _ _)]

private lemma w692498 {ι : Type*} (t : ι → ℝ) (ht : (Function.support t).Finite) :
    ((∑' i, ((t i : EReal)).toENNReal : ENNReal) : EReal) -
        ((∑' i, (-(t i : EReal)).toENNReal : ENNReal) : EReal) = ((∑ᶠ i, t i : ℝ) : EReal) := by
  set S := ht.toFinset with w677583
  have hS : ∀ i ∉ S, t i = 0 := fun i hi => by
    simpa [w677583, Function.mem_support] using hi
  have hneg : ∀ i, -(t i : EReal) = ((-t i : ℝ) : EReal) := fun i => (EReal.coe_neg _).symm
  simp only [hneg]
  rw [w557790 t S hS, w557790 (fun i => -t i) S (fun i hi => by simp [hS i hi]),
    ← EReal.coe_sub, ← Finset.sum_sub_distrib, finsum_eq_sum_of_support_subset t (s := S)
      fun i hi => by_contra fun h => hi (hS i h)]
  simp only [max_zero_sub_eq_self]

public theorem w955625 : w025282 := by
  intro g L K _ _ _ _ m hreg hfin w107972
  set t : HeightOneSpectrum (𝓞 L) → ℝ := fun w => (m.w229363 w).toReal with w709570
  have hF : ∀ w, m.w229363 w = (t w : EReal) :=
    fun w => (EReal.coe_toReal (w107972 w).1 (w107972 w).2).symm
  have ht : (Function.support t).Finite :=
    hfin.subset fun w hw => by
      simp only [Function.mem_support, w709570] at hw ⊢
      intro h
      exact hw (by rw [h, EReal.toReal_zero])
  have w495274 : m.w548492 = ((∑ᶠ w, t w : ℝ) : EReal) := by
    unfold w219925.w548492
    simp only [hF]
    exact w692498 t ht
  have w075085 : ∀ s : L →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.w484065 s) =
      (((1 / 2 : ℝ) * Real.log (m.w484065 s).toReal : ℝ) : EReal) := fun s => by
    rw [ENNReal.log_pos_real (hreg s).1.ne' (hreg s).2.ne, ← EReal.coe_mul]
  unfold w219925.w309385
  rw [w495274, Finset.sum_congr rfl fun s _ => w075085 s, ← w531132, ← EReal.coe_add,
    ← EReal.coe_neg]

end w439130.w611278
