module
public import P.M95510
public import P.M00286
public import P.M08896
public import P.M39198
public import P.M01803
import P.M51302
import P.M25131
import P.M56492
import P.M03228
import P.M94734
import P.M72875
import P.M78089
import P.M99878

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem w350687 (w : w178017 L) {P : Nat.Primes} (hP : P ∈ w.w467740) (y : w.W.M.F) :
    w.v040221 P y = (w.res (w.w526876 P hP)).w420401 y := by
  unfold w178017.v040221
  rw [dif_pos hP]
  rfl

private theorem w005436 (w : w178017 L) {P : Nat.Primes} (hP : P ∈ w.w467740) (A : ℝ≥0) (y : w.W.M.F) :
    w.v040221 P (y.v311397 A) = (w.v040221 P y).v311397 A := by
  rw [w350687 w hP, w350687 w hP]
  exact w507421.w757567 _ A y

private theorem w543693 (w : w178017 L) {P : Nat.Primes} (hP : P ∈ w.w467740) (y : w.W.M.F) :
    w.v040221 P y.w219048 = (w.v040221 P y).w219048 := by
  rw [w350687 w hP, w350687 w hP]
  exact w507421.w767305 _ y

private theorem w341831 (w : w178017 L) {P : Nat.Primes} (hP : P ∈ w.w467740) (y : w.W.M.F) :
    (w.v040221 P y).v463997 = y.v463997 ∧ w225675 (w.v040221 P y) = w225675 y := by
  rw [w350687 w hP]
  exact v166225.w194888 w.tov166225 (w.w526876 P hP) y

theorem w381202 (w : w178017 L) {P : Nat.Primes} {n : ℕ} {τ₁ τ₂ : ℝ} {E E' : σ → w131897 → ZMod ((P : ℕ) ^ n)}
    {V : σ → w131897 → 𝓞 L} (hE : w.w098394 P n τ₁ E V) (w745764 : w.w098394 P n τ₂ E' V) (α : σ) :
    v780494 (fun o => E α o ≠ E' α o) ≤ τ₁ + τ₂ := by
  have h := w181844.w278166 (hE.2 α) (w745764.2 α)
  refine le_trans (w181844.w344807 fun o ho => ?_) h
  by_contra hc
  push_neg at hc
  exact ho (hc.1.trans hc.2.symm)

theorem w178017.w462912 (w : w178017 L) {ω : v052466} {S G : ℝ} (hreg : w.w913560 ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → w131897 → 𝓞 L} (ht : w.w733139 ω S n a V) {y : w.W.M.F} {R B : ℝ}
    (hy : w.IsRat y R B) {ν : ℝ} (hν : 1 ≤ ν) (w494274 : ν ≤ S ^ 2)
    (w254702 : ∀ P ∈ ω.S, ∀ E : σ → w131897 → ZMod ((P : ℕ) ^ n), (w369767 fun o α => E α o) →
      w225675 (w.v886128.v896483 P n (a P) E) ≤ ν)
    (E : (P : Nat.Primes) → σ → w131897 → ZMod ((P : ℕ) ^ n)) (hE : ∀ P ∈ ω.S, w.w098394 P n (4 * v918804 S) (E P) V)
    {g : Nat.Primes → ℝ} (hg : ∀ P, 0 ≤ g P) {e : ℝ} (he : e ≤ S + 1) (w112245 : ∑ P ∈ ω.S, ω.w P * g P ≤ e)
    (w337904 : ω.w953472 (S⁻¹ ^ 9) fun P => dist (w.v040221 P y) (w.v886128.v896483 P n (a P) (E P)) ≤ g P + S⁻¹ ^ 2) :
    w.w006080 ω S n a V (20 * ν * Real.sqrt (1 + Real.log (ν * S)) + (e * (1 + 1 / S) + 1 / S)) B (e + 1 / S) := by
  classical
  obtain ⟨⟨hS, -, -, -⟩, hIn, -⟩ := hreg
  have hS0 : 0 < S := by linarith
  obtain ⟨-, hcard, htP⟩ := ht
  have h7 : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) := ω.w899016
  have w671926 : 0 ≤ 20 * ν * Real.sqrt (1 + Real.log (ν * S)) := by positivity
  have w010422 : 20 * ν * Real.sqrt (1 + Real.log (ν * S)) ≤ S ^ 3 - 2 * S ^ 2 := w725360 hS hν w494274
  have htail : ∀ P ∈ ω.S, ∀ E' : σ → w131897 → ZMod ((P : ℕ) ^ n), (w369767 fun o α => E' α o) →
      dist (w.v886128.v896483 P n (a P) E') ((w.v886128.v896483 P n (a P) E').v311397 (20 * ν * Real.sqrt (1 + Real.log (ν * S))).toNNReal) ≤
        1 / (3 * S) := fun P hP E' w745764 =>
    w008422 (fun k => w.v886128.w781491 P (h7 P hP) (htP P hP).1 w745764 k) hS hν w494274 (w254702 P hP E' w745764)
  generalize w948971 : 20 * ν * Real.sqrt (1 + Real.log (ν * S)) = A at w671926 w010422 htail ⊢
  have ha0 : ((A.toNNReal : ℝ≥0) : ℝ) = A := Real.coe_toNNReal _ w671926
  have he0 : 0 ≤ e := le_trans (Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (hg P)) w112245
  have w910811 : 0 < S⁻¹ := inv_pos.2 hS0
  have w585401 : S⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
  have hsS : S⁻¹ * S = 1 := inv_mul_cancel₀ hS0.ne'
  have w828293 : 1 / S = S⁻¹ := one_div S
  have w803891 : 1 / (3 * S) = S⁻¹ / 3 := by rw [one_div, mul_inv]; ring
  have w850081 : ∀ P ∈ ω.S, ∀ E' : σ → w131897 → ZMod ((P : ℕ) ^ n), (w369767 fun o α => E' α o) →
      (w.v886128.v896483 P n (a P) E').v463997 = 0 := fun P hP E' w745764 => w.v886128.w335658 P (h7 P hP) (htP P hP).1 w745764
  have w409173 : ∀ P ∈ ω.S, ∀ E' : σ → w131897 → ZMod ((P : ℕ) ^ n), (w369767 fun o α => E' α o) →
      dist ((w.v040221 P y).v311397 A.toNNReal) (w.v886128.v896483 P n (a P) E') ≤
        dist (w.v040221 P y) (w.v886128.v896483 P n (a P) E') + 1 / (3 * S) := by
    intro P hP E' w745764
    have h1 : dist ((w.v040221 P y).v311397 A.toNNReal) ((w.v886128.v896483 P n (a P) E').v311397 A.toNNReal) ≤
        dist (w.v040221 P y) (w.v886128.v896483 P n (a P) E') := by
      simpa using (w560912.w743507 A.toNNReal).dist_le_mul (w.v040221 P y) (w.v886128.v896483 P n (a P) E')
    have h2 := htail P hP E' w745764
    rw [dist_comm] at h2
    exact (dist_triangle _ ((w.v886128.v896483 P n (a P) E').v311397 A.toNNReal) _).trans (add_le_add h1 h2)
  have w251914 : S⁻¹ ^ 9 ≤ S⁻¹ / 2 := by
    have w376869 : S⁻¹ ^ 8 ≤ 1 / 2 :=
      le_trans (pow_le_of_le_one w910811.le (by linarith) (by norm_num)) (by linarith)
    calc S⁻¹ ^ 9 = S⁻¹ ^ 8 * S⁻¹ := pow_succ _ _
      _ ≤ 1 / 2 * S⁻¹ := by gcongr
      _ = S⁻¹ / 2 := by ring
  have hε : S⁻¹ ^ 9 < 1 := by linarith
  obtain ⟨P0, hP0, w307765, hg0⟩ := v052466.w953472.w348003 ω w337904 hε g hg w112245
  have w229887 : g P0 ≤ e * (1 + 1 / S) := by
    refine hg0.trans ?_
    rw [div_le_iff₀ (by linarith), w828293]
    have w456038 : e * S⁻¹ ^ 9 ≤ e * (S⁻¹ / 2) := mul_le_mul_of_nonneg_left w251914 he0
    have w475049 : e * S⁻¹ * S⁻¹ ^ 9 ≤ e * S⁻¹ * (1 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg he0 w910811.le)
    have : e * (1 + S⁻¹) * (1 - S⁻¹ ^ 9) = e + e * S⁻¹ - e * S⁻¹ ^ 9 - e * S⁻¹ * S⁻¹ ^ 9 := by ring
    rw [this]; linarith
  have w177146 : |(y.v311397 A.toNNReal).v463997| ≤ e * (1 + 1 / S) + 1 / S := by
    have w175549 : w369767 fun o α => E P0 α o := (hE P0 hP0).1
    have h1 := (w357961.w080701.w473092 (v155653.w136977 _) ((w.v040221 P0 y).v311397 A.toNNReal)
      (w850081 P0 hP0 (E P0) w175549)).2
    have hm : ((w.v040221 P0 y).v311397 A.toNNReal).v463997 = (y.v311397 A.toNNReal).v463997 := by
      rw [← w005436 w (hIn hP0), (w341831 w (hIn hP0) _).1]
    rw [hm] at h1
    have h2 := w409173 P0 hP0 (E P0) w175549
    have w344415 : S⁻¹ ^ 2 + 1 / (3 * S) ≤ 1 / S := by rw [w803891, w828293]; nlinarith
    linarith [w307765]
  have hyr : w.IsRat (y.v311397 A.toNNReal).w219048 (A + (e * (1 + 1 / S) + 1 / S)) B := by
    refine (hy.v311397 A.toNNReal).mono ?_ le_rfl
    rw [ha0]; linarith [w177146]
  have w797648 : A + (e * (1 + 1 / S) + 1 / S) ≤ S ^ 3 := by
    have h1 : e * (1 + 1 / S) ≤ (S + 1) * (1 + 1 / 100) :=
      mul_le_mul he (by rw [w828293]; linarith) (by positivity) (by linarith)
    have h2 : 1 / S ≤ 1 / 100 := by rw [w828293]; exact w585401
    nlinarith
  set Q : Nat.Primes → Prop := fun P => dist (w.v040221 P y) (w.v886128.v896483 P n (a P) (E P)) ≤ g P + S⁻¹ ^ 2 with w880091
  set c0 : ℝ := S⁻¹ ^ 2 + S⁻¹ ^ 4 + 1 / (3 * S) with hc0
  have w614570 : 0 ≤ c0 := by positivity
  have w910168 : 0 ≤ A + (e * (1 + 1 / S) + 1 / S) + ν := by positivity
  refine ⟨(y.v311397 A.toNNReal).w219048, fun P => g P + c0 + (if ¬ Q P then A + (e * (1 + 1 / S) + 1 / S) + ν else 0),
    hyr, ?_, ?_, ?_⟩
  · intro P
    dsimp only
    split_ifs <;> linarith [hg P]
  · dsimp only
    have hw : ∀ P, ω.w P * (g P + c0 + (if ¬ Q P then A + (e * (1 + 1 / S) + 1 / S) + ν else 0)) =
        ω.w P * g P + ω.w P * c0 + (if ¬ Q P then ω.w P * (A + (e * (1 + 1 / S) + 1 / S) + ν) else 0) := by
      intro P; split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun P _ => hw P), Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ω.w654244, ← Finset.sum_filter, ← Finset.sum_mul]
    have w373821 : ∑ P ∈ ω.S.filter (fun P => ¬ Q P), ω.w P ≤ S⁻¹ ^ 9 := by
      have h := w337904
      unfold v052466.w953472 at h
      convert h using 3
    have w533442 : 0 ≤ ∑ P ∈ ω.S.filter (fun P => ¬ Q P), ω.w P := Finset.sum_nonneg fun P _ => ω.nonneg P
    have hb : (∑ P ∈ ω.S.filter (fun P => ¬ Q P), ω.w P) * (A + (e * (1 + 1 / S) + 1 / S) + ν) ≤
        S⁻¹ ^ 9 * (2 * S ^ 3) := by
      have : A + (e * (1 + 1 / S) + 1 / S) + ν ≤ 2 * S ^ 3 := by nlinarith
      exact mul_le_mul w373821 this w910168 (by positivity)
    have w911673 : S⁻¹ ^ 9 * (2 * S ^ 3) = 2 * S⁻¹ ^ 6 := by
      rw [show S⁻¹ ^ 9 * (2 * S ^ 3) = 2 * S⁻¹ ^ 6 * (S⁻¹ * S) ^ 3 by ring, hsS]; ring
    have hfin : c0 + 2 * S⁻¹ ^ 6 ≤ 1 / S := by
      rw [hc0, w803891, w828293]
      have w105579 : S⁻¹ ^ 2 ≤ S⁻¹ / 100 := by nlinarith
      have w862949 : S⁻¹ ^ 4 ≤ S⁻¹ / 100 := by
        have : S⁻¹ ^ 4 ≤ S⁻¹ ^ 2 := pow_le_pow_of_le_one w910811.le (by linarith) (by norm_num)
        linarith
      have w330112 : S⁻¹ ^ 6 ≤ S⁻¹ / 100 := by
        have : S⁻¹ ^ 6 ≤ S⁻¹ ^ 2 := pow_le_pow_of_le_one w910811.le (by linarith) (by norm_num)
        linarith
      linarith
    linarith
  · intro P hP E' w745764
    dsimp only
    have w418967 : w.v040221 P (y.v311397 A.toNNReal).w219048 = ((w.v040221 P y).v311397 A.toNNReal).w219048 := by
      rw [w543693 w (hIn hP), w005436 w (hIn hP)]
    rw [w418967]
    have w783851 : w369767 fun o α => E' α o := w745764.1
    by_cases hq : Q P
    · have h1 := (w357961.w080701.w473092 (v155653.w136977 _) ((w.v040221 P y).v311397 A.toNNReal)
        (w850081 P hP E' w783851)).1
      have h2 := w409173 P hP E' w783851
      have w551961 : 0 ≤ 5 * v918804 S := by unfold v918804; positivity
      have hτ1 : 5 * v918804 S ≤ 1 := by
        unfold v918804
        have : S⁻¹ ^ 20 ≤ S⁻¹ := pow_le_of_le_one w910811.le (by linarith) (by norm_num)
        linarith
      have hd := w.v886128.w016761 P (htP P hP).1 (ϱ := S) (fun α m μ => (htP P hP).2.1 α m μ) (hE P hP).1 w783851
        w551961 hτ1 (fun α => by have := w883580.Field.v690086.w381202 w (hE P hP) w745764 α; linarith)
      have w823810 : 0 ≤ (n : ℝ) * Real.log P := mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by exact_mod_cast (P.2.one_lt.le)))
      have hk := w265178 hS w551961 le_rfl w823810 (htP P hP).2.2.1
      have hκ : 0 ≤ w001460 (5 * v918804 S) (n * Real.log P) := Real.sqrt_nonneg _
      have h3 : dist (w.v886128.v896483 P n (a P) (E P)) (w.v886128.v896483 P n (a P) E') ≤ S⁻¹ ^ 4 := by
        calc dist (w.v886128.v896483 P n (a P) (E P)) (w.v886128.v896483 P n (a P) E')
            ≤ 4 * S * Fintype.card σ * w001460 (5 * v918804 S) (n * Real.log P) := hd
          _ ≤ 4 * S * S * w001460 (5 * v918804 S) (n * Real.log P) := by gcongr
          _ ≤ S⁻¹ ^ 4 := hk
      have hq' : dist (w.v040221 P y) (w.v886128.v896483 P n (a P) (E P)) ≤ g P + S⁻¹ ^ 2 := hq
      have h4 : dist (w.v040221 P y) (w.v886128.v896483 P n (a P) E') ≤ g P + S⁻¹ ^ 2 + S⁻¹ ^ 4 :=
        (dist_triangle _ (w.v886128.v896483 P n (a P) (E P)) _).trans (add_le_add hq' h3)
      simp only [hq, not_true_eq_false, if_false, add_zero]
      rw [hc0]
      linarith
    · have hn1 : w225675 (((w.v040221 P y).v311397 A.toNNReal).w219048) ≤ A + (e * (1 + 1 / S) + 1 / S) := by
        rw [← w418967, (w341831 w (hIn hP) _).2]
        exact (hyr.range.w847700 w.W.mass).1
      have hn2 := w254702 P hP E' w783851
      have h5 := w494834 (((w.v040221 P y).v311397 A.toNNReal).w219048) (w.v886128.v896483 P n (a P) E')
      have w911673 : dist (((w.v040221 P y).v311397 A.toNNReal).w219048) (w.v886128.v896483 P n (a P) E') ≤
          A + (e * (1 + 1 / S) + 1 / S) + ν := h5.trans (add_le_add hn1 hn2)
      simp only [hq, not_false_eq_true, if_true]
      linarith [hg P]

end w883580.Field.v690086
