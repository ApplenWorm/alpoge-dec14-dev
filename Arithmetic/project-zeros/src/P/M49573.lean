import Mathlib
import P.M98769
import P.M30070

namespace v648205

namespace w507089

namespace w413431

variable {A : Type*} [AddCommGroup A]

private theorem w896781 {B : Type*} [AddCommGroup B] [Finite B] (K R : AddSubgroup B)
    (h : R ≤ K) : Nat.card (K ⧸ R.addSubgroupOf K) * Nat.card R = Nat.card K := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (R.addSubgroupOf K)]
  rw [Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe h).toEquiv]

private theorem w512181 {B : Type*} [AddCommGroup B] [Finite B] (f : AddMonoid.End B) :
    Nat.card f.ker * Nat.card f.range = Nat.card B := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv, mul_comm]

theorem w777777 [Finite A] (σ : AddMonoid.End A) (n : ℕ) (hσ : σ ^ n = 1) :
    Nat.card (v019152 σ n) = Nat.card (w881043 σ n) := by
  have h1 := w896781 (1 - σ).ker (w917488 σ n).range (w179303 σ n hσ)
  have h2 := w896781 (w917488 σ n).ker (1 - σ).range (w391202 σ n hσ)
  have h3 := w512181 (1 - σ)
  have h4 := w512181 (w917488 σ n)
  have p1 : 0 < Nat.card (1 - σ).range := Nat.card_pos
  have p2 : 0 < Nat.card (w917488 σ n).range := Nat.card_pos
  change Nat.card ((1 - σ).ker ⧸ (w917488 σ n).range.addSubgroupOf (1 - σ).ker) =
    Nat.card ((w917488 σ n).ker ⧸ (1 - σ).range.addSubgroupOf (w917488 σ n).ker)
  have key : Nat.card ((1 - σ).ker ⧸ (w917488 σ n).range.addSubgroupOf (1 - σ).ker) *
      (Nat.card (w917488 σ n).range * Nat.card (1 - σ).range) =
      Nat.card ((w917488 σ n).ker ⧸ (1 - σ).range.addSubgroupOf (w917488 σ n).ker) *
      (Nat.card (w917488 σ n).range * Nat.card (1 - σ).range) := by
    calc _ = Nat.card A := by rw [← mul_assoc, h1, h3]
      _ = _ := by rw [← h4, ← h2]; ring
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos p2 p1) key

theorem w513753 [Finite A] (σ : AddMonoid.End A) (n : ℕ) (hσ : σ ^ n = 1) :
    w878995 σ n ∧ w020314 σ n = 1 := by
  have w085608 : Finite (v019152 σ n) :=
    inferInstanceAs (Finite ((1 - σ).ker ⧸ (w917488 σ n).range.addSubgroupOf (1 - σ).ker))
  have f1 : Finite (w881043 σ n) :=
    inferInstanceAs (Finite ((w917488 σ n).ker ⧸ (1 - σ).range.addSubgroupOf (w917488 σ n).ker))
  refine ⟨⟨w085608, f1⟩, ?_⟩
  have p : 0 < Nat.card (v019152 σ n) :=
    haveI : Nonempty (v019152 σ n) := ⟨0⟩
    Nat.card_pos
  unfold w020314
  rw [← w777777 σ n hσ]
  have : (Nat.card (v019152 σ n) : ℚ) ≠ 0 := by exact_mod_cast p.ne'
  exact div_self this

end w413431

end w507089

end v648205
