module
public import P.M15766

@[expose] public section

noncomputable section

namespace w439130.w611278

open NumberField IsDedekindDomain

private lemma w921856 {ι : Type*} (s : Finset ι) (r : ι → ℝ) :
    ((∑ i ∈ s, r i : ℝ) : EReal) = ∑ i ∈ s, (r i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma w159405 {ι : Type*} (f : ι → EReal) (htop : ∀ i, f i ≠ ⊤)
    (hfin : (Function.support f).Finite) : ∑' i, (f i).toENNReal ≠ ⊤ := by
  rw [tsum_eq_sum (s := hfin.toFinset) fun i hi => by
    rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hi
    rw [hi, EReal.toENNReal_zero]]
  exact ENNReal.sum_ne_top.2 fun i _ => EReal.toENNReal_ne_top_iff.2 (htop i)

private lemma w350249 {ι : Type*} (f : ι → EReal) (htop : ∀ i, f i ≠ ⊤)
    (hbot : ∀ i, f i ≠ ⊥) (hfin : (Function.support f).Finite) :
    ∃ r : ℝ, ((∑' i, (f i).toENNReal : ENNReal) : EReal) -
      ((∑' i, (-f i).toENNReal : ENNReal) : EReal) = (r : EReal) := by
  have ha := w159405 f htop hfin
  have hb := w159405 (fun i => -f i)
    (fun i h => hbot i (EReal.neg_eq_top_iff.1 h)) (hfin.subset fun i hi h0 => hi (by simp [h0]))
  refine ⟨(∑' i, (f i).toENNReal).toReal - (∑' i, (-f i).toENNReal).toReal, ?_⟩
  rw [EReal.coe_sub, EReal.coe_ennreal_toReal ha, EReal.coe_ennreal_toReal hb]

theorem w258625 : w409825 := by
  intro g L K _ _ _ _ m hreg hbot hc hfin
  obtain ⟨c, -, hcle⟩ := hc
  have htop : ∀ w, m.w229363 w ≠ ⊤ := fun w =>
    ne_top_of_le_ne_top (EReal.coe_ne_top _) (hcle w)
  obtain ⟨a, ha⟩ := w350249 m.w229363 htop hbot hfin
  have w075085 : ∀ s : L →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.w484065 s) =
      ((1 / 2 * Real.log (m.w484065 s).toReal : ℝ) : EReal) := fun s => by
    rw [ENNReal.log_pos_real (hreg s).1.ne' (hreg s).2.ne, ← EReal.coe_mul]
  refine ⟨-(a + ∑ s : L →+* ℂ, 1 / 2 * Real.log (m.w484065 s).toReal), ?_⟩
  unfold w219925.w309385 w219925.w548492
  rw [ha, Finset.sum_congr rfl fun s _ => w075085 s, ← w921856, ← EReal.coe_add,
    ← EReal.coe_neg]

end w439130.w611278
