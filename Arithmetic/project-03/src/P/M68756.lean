module
public import P.M12422

noncomputable section

namespace w439130.w611278

open NumberField Module

private lemma w346451 {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma w864717 {n : ℝ} (hn : 0 ≤ n) (a : ℝ) {x y : EReal}
    (h : y ≤ (n : EReal) * x) :
    (n : EReal) * -(x + (a : EReal)) ≤ -(y + ((n * a : ℝ) : EReal)) := by
  rcases hn.eq_or_lt with rfl | hn
  · simp only [EReal.coe_zero, zero_mul] at h ⊢
    simpa using EReal.neg_le_neg_iff.2 h
  induction x using EReal.rec with
  | bot =>
    rw [EReal.coe_mul_bot_of_pos hn, le_bot_iff] at h
    rw [h, EReal.bot_add, EReal.neg_bot]
    exact le_top
  | top =>
    rw [EReal.top_add_coe, EReal.neg_top, EReal.coe_mul_bot_of_pos hn]
    exact bot_le
  | coe x =>
    induction y using EReal.rec with
    | bot => rw [EReal.bot_add, EReal.neg_bot]; exact le_top
    | top =>
      rw [← EReal.coe_mul] at h
      exact absurd h (not_le.2 (EReal.coe_lt_top _))
    | coe y =>
      rw [← EReal.coe_mul, EReal.coe_le_coe_iff] at h
      rw [← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_neg,
        EReal.coe_le_coe_iff]
      nlinarith

variable {g : ℕ}

private lemma w731209 {K E : Type} [Field K] [NumberField K] [Field E] [Algebra K E]
    (m : w219925 K E g) (hm : m.v703907) :
    ∑ s : K →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.w484065 s) =
      ((∑ s : K →+* ℂ, 1 / 2 * Real.log (m.w484065 s).toReal : ℝ) : EReal) := by
  rw [w346451]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ENNReal.log_pos_real (hm s).1.ne' (hm s).2.ne, ← EReal.coe_mul]

private lemma w662617 {K L E E' : Type} [Field K] [Field L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (m : w219925 K E g)
    (m' : w219925 L E' g) (hm : m.v703907)
    (w075085 : ∀ s : L →+* ℂ, m'.w484065 s = m.w484065 (s.comp (algebraMap K L))) :
    m'.v703907 := fun s => by
  rw [w075085]
  exact hm _

private lemma w353749 {K L E E' : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [Field E] [Algebra K E] [Field E'] [Algebra L E']
    (hsum : w082032) (m : w219925 K E g) (m' : w219925 L E' g)
    (hm : m.v703907)
    (w075085 : ∀ s : L →+* ℂ, m'.w484065 s = m.w484065 (s.comp (algebraMap K L)))
    (hF : m'.w548492 ≤ ((finrank K L : ℝ) : EReal) * m.w548492) :
    ((finrank K L : ℝ) : EReal) * m.w309385 ≤ m'.w309385 := by
  have hm' := w662617 m m' hm w075085
  unfold w219925.w309385
  rw [w731209 m hm, w731209 m' hm']
  have hA : ∑ s : L →+* ℂ, 1 / 2 * Real.log (m'.w484065 s).toReal =
      (finrank K L : ℝ) * ∑ s : K →+* ℂ, 1 / 2 * Real.log (m.w484065 s).toReal := by
    simp_rw [w075085]
    exact hsum K L fun t => 1 / 2 * Real.log (m.w484065 t).toReal
  rw [hA]
  exact w864717 (Nat.cast_nonneg _) _ hF

public theorem w839077 : w992582 := by
  intro w121828 hsum hfin g K L E E' _ _ _ _ _ _ _ _ _ φ hφ hE m hm
  obtain ⟨m', w721131, hcoeff, w075085⟩ := w121828 g K L E E' φ hφ m
  have hm' := w662617 m m' hm w075085
  exact ⟨m', hm', w353749 hsum m m' hm w075085
    (hfin g K L E E' φ hφ hE m m' hm hm' w721131 hcoeff)⟩

end w439130.w611278
