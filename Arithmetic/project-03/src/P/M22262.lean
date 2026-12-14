module
public import P.M18511

@[expose] public section

noncomputable section

namespace w439130.w611278

open NumberField Module

private lemma w290597 {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma w728767 {n : ℝ} (hn : 0 ≤ n) (a : ℝ) (x : EReal) :
    (n : EReal) * -(x + (a : EReal)) = -((n : EReal) * x + ((n * a : ℝ) : EReal)) := by
  rcases hn.eq_or_lt with rfl | hn
  · simp
  induction x using EReal.rec with
  | bot =>
    rw [EReal.bot_add, EReal.neg_bot, EReal.coe_mul_bot_of_pos hn, EReal.bot_add, EReal.neg_bot,
      EReal.coe_mul_top_of_pos hn]
  | top =>
    rw [EReal.top_add_coe, EReal.neg_top, EReal.coe_mul_bot_of_pos hn,
      EReal.coe_mul_top_of_pos hn, EReal.top_add_coe, EReal.neg_top]
  | coe x =>
    rw [← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
      ← EReal.coe_neg, EReal.coe_eq_coe_iff]
    ring

variable {g : ℕ}

private lemma w486292 {K E : Type} [Field K] [NumberField K] [Field E] [Algebra K E]
    (m : w219925 K E g) (hm : m.v703907) :
    ∑ s : K →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.w484065 s) =
      ((∑ s : K →+* ℂ, 1 / 2 * Real.log (m.w484065 s).toReal : ℝ) : EReal) := by
  rw [w290597]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ENNReal.log_pos_real (hm s).1.ne' (hm s).2.ne, ← EReal.coe_mul]

public theorem w271963 : w095605 := by
  intro w552858 w006045 w234977 g K L E E' _ _ _ _ _ _ _ _ _ φ hφ hE m m' hm hm' w721131 hcoeff w075085
  have hfin : m'.w548492 = ((finrank K L : ℝ) : EReal) * m.w548492 :=
    w006045 K L m.w229363 m'.w229363 fun w w' hw =>
      w552858 g K L E E' φ hφ hE m m' hm hm' w721131 hcoeff w w' hw
  have w557971 : ∑ s : L →+* ℂ, 1 / 2 * Real.log (m'.w484065 s).toReal =
      (finrank K L : ℝ) * ∑ s : K →+* ℂ, 1 / 2 * Real.log (m.w484065 s).toReal := by
    simp_rw [w075085]
    exact w234977 K L fun t => 1 / 2 * Real.log (m.w484065 t).toReal
  unfold w219925.w309385
  rw [w486292 m hm, w486292 m' hm', w557971, hfin,
    w728767 (Nat.cast_nonneg _)]

end w439130.w611278
