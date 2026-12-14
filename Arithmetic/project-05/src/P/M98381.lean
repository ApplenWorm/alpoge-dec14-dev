module
public import P.M37832

@[expose] public section

noncomputable section
namespace w439130.w859866.w451509
open Polynomial w439130.w859866

namespace w188751

private def w327467 (g G : ℤ[X]) : Prop := ∀ i, |g.coeff i| ≤ G.coeff i

private def w579445 (G : ℤ[X]) : Prop := ∀ i, 0 ≤ G.coeff i

private lemma w883749 {G H : ℤ[X]} (hG : w579445 G) (hH : w579445 H) : w579445 (G * H) := by
  intro k
  rw [coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hG _) (hH _)

private lemma w843636 {g h G H : ℤ[X]} (hg : w327467 g G) (hh : w327467 h H) :
    w327467 (g * h) (G * H) := by
  intro k
  rw [coeff_mul, coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (hg _) (hh _) (abs_nonneg _) ((abs_nonneg _).trans (hg _))

private lemma w933192 {g h G H : ℤ[X]} (hg : w327467 g G) (hh : w327467 h H) :
    w327467 (g + h) (G + H) := by
  intro k
  rw [coeff_add, coeff_add]
  exact (abs_add_le _ _).trans (add_le_add (hg k) (hh k))

private lemma w873170 {g G : ℤ[X]} (c : ℤ) (hg : w327467 g G) : w327467 (C c * g) (C |c| * G) := by
  intro k
  rw [coeff_C_mul, coeff_C_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hg k) (abs_nonneg c)

private lemma w914764 {g G : ℤ[X]} (hg : w327467 g G) (hG : w579445 G) (n : ℕ) :
    w327467 (g ^ n) (G ^ n) ∧ w579445 (G ^ n) := by
  induction n with
  | zero =>
    refine ⟨fun k => ?_, fun k => ?_⟩ <;>
    · simp only [pow_zero, coeff_one]
      split_ifs <;> simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ⟨w843636 ih.1 hg, w883749 ih.2 hG⟩

private lemma w157587 {s : ℤ} {W : ℕ} (hs : |s| ≤ W) :
    w327467 (X + C s) (X + C (W : ℤ)) ∧ w579445 (X + C (W : ℤ)) := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · simp only [coeff_add, coeff_X, coeff_C]
    split_ifs <;> simp_all
  · simp only [coeff_add, coeff_X, coeff_C]
    split_ifs <;> simp_all

private def w312227 (f : ℤ[X]) (W : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range (f.natDegree + 1), C |f.coeff i| * (X + C (W : ℤ)) ^ i

private lemma w981426 {f : ℤ[X]} {s : ℤ} {W : ℕ} (hs : |s| ≤ W) :
    w327467 (f.comp (X + C s)) (w312227 f W) ∧ w579445 (w312227 f W) := by
  obtain ⟨hm, hn⟩ := w157587 hs
  have hf : f.comp (X + C s) = ∑ i ∈ Finset.range (f.natDegree + 1), C (f.coeff i) * (X + C s) ^ i := by
    conv_lhs => rw [f.as_sum_range_C_mul_X_pow]
    simp [sum_comp]
  rw [hf, w312227]
  induction Finset.range (f.natDegree + 1) using Finset.induction_on with
  | empty => exact ⟨fun k => by simp, fun k => by simp⟩
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    obtain ⟨hp, hq⟩ := w914764 hm hn a
    refine ⟨w933192 (w873170 _ hp) ih.1, fun k => ?_⟩
    rw [coeff_add, coeff_C_mul]
    exact add_nonneg (mul_nonneg (abs_nonneg _) (hq k)) (ih.2 k)

private lemma w557083 {f : ℤ[X]} {S : Finset ℤ} {W : ℕ} (hS : ∀ s ∈ S, |s| ≤ W) :
    w327467 (w503104 f S) (w312227 f W ^ S.card) := by
  unfold w503104
  induction S using Finset.induction_on with
  | empty =>
    intro k
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, coeff_one]
    split_ifs <;> simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have h1 := w981426 (f := f) (hS a (Finset.mem_insert_self a t))
    exact w843636 h1.1 (ih fun s hs => hS s (Finset.mem_insert_of_mem hs))

private lemma w569168 {G : ℤ[X]} (hG : w579445 G) (k : ℕ) : G.coeff k ≤ G.eval 1 := by
  rw [eval_eq_sum_range]
  simp only [one_pow, mul_one]
  by_cases hk : k ≤ G.natDegree
  · exact Finset.single_le_sum (fun i _ => hG i) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hk)]
    exact Finset.sum_nonneg fun i _ => hG i

private lemma w806658 (f : ℤ[X]) (W : ℕ) :
    (w312227 f W).eval 1 ≤
      (∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i|) * (1 + (W : ℤ)) ^ f.natDegree := by
  rw [w312227, eval_finsetSum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by omega) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
    (abs_nonneg _)

private lemma w328112 (f : ℤ[X]) {J : ℕ} {S : Finset ℤ} {W : ℕ} (w513829 : S.card ≤ J)
    (hS : ∀ s ∈ S, |s| ≤ W) (k : ℕ) :
    |(w503104 f S).coeff k| ≤
      (max 1 (∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i|) * (1 + (W : ℤ)) ^ f.natDegree) ^ J := by
  set H := max 1 (∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i|)
  have hW : (1 : ℤ) ≤ (1 + (W : ℤ)) ^ f.natDegree := one_le_pow₀ (by omega)
  have hB : 1 ≤ H * (1 + (W : ℤ)) ^ f.natDegree := one_le_mul_of_one_le_of_one_le (le_max_left _ _) hW
  have hn := (w981426 (f := f) (s := 0) (W := W) (by simp)).2
  have h0 : 0 ≤ (w312227 f W).eval 1 :=
    (hn 0).trans (w569168 hn 0)
  refine (w557083 hS k).trans ((w569168 (w914764
    (w981426 (f := f) (s := 0) (W := W) (by simp)).1 hn S.card).2 k).trans ?_)
  rw [eval_pow]
  calc (w312227 f W).eval 1 ^ S.card ≤ (H * (1 + (W : ℤ)) ^ f.natDegree) ^ S.card :=
        pow_le_pow_left₀ h0 ((w806658 f W).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))) _
    _ ≤ _ := pow_le_pow_right₀ hB w513829

private lemma w808493 {f : ℤ[X]} {H : ℕ} (hf : ∀ i, |f.coeff i| ≤ (H : ℤ)) :
    max 1 (∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i|) ≤ (((f.natDegree + 1) * (H + 1) : ℕ) : ℤ) := by
  have hsum : ∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i| ≤ ((f.natDegree + 1 : ℕ) : ℤ) * (H : ℤ) := by
    calc ∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i|
        ≤ ∑ _i ∈ Finset.range (f.natDegree + 1), (H : ℤ) := Finset.sum_le_sum fun i _ => hf i
      _ = ((f.natDegree + 1 : ℕ) : ℤ) * (H : ℤ) := by simp
  have h0 : (0 : ℤ) ≤ (f.natDegree : ℤ) := by positivity
  have h1 : (0 : ℤ) ≤ (H : ℤ) := by positivity
  refine max_le ?_ (hsum.trans ?_) <;> push_cast <;> nlinarith

end w188751

open w188751 in
theorem w052854 : w188751 := by
  intro f H J hf S W w513829 hS k
  set B := max 1 (∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i|)
  have hk := w328112 f w513829 hS k
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast le_max_left _ _
  have w638418 : (B : ℝ) ≤ (((f.natDegree + 1) * (H + 1) : ℕ) : ℝ) := by
    exact_mod_cast w808493 hf
  have hW : (1 : ℝ) ≤ 1 + W := by simp
  have w462571 : (1 : ℝ) ≤ ((B : ℝ) * (1 + W) ^ f.natDegree) ^ J :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le hB1 (one_le_pow₀ hW))
  have hmax : max 1 |((w503104 f S).coeff k : ℝ)| ≤ ((B : ℝ) * (1 + W) ^ f.natDegree) ^ J := by
    refine max_le w462571 ?_
    rw [← Int.cast_abs]
    exact_mod_cast hk
  calc Real.log (max 1 |((w503104 f S).coeff k : ℝ)|)
      ≤ Real.log (((B : ℝ) * (1 + W) ^ f.natDegree) ^ J) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
    _ = J * Real.log B + J * f.natDegree * Real.log (1 + W) := by
        rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
        ring
    _ ≤ J * Real.log (((f.natDegree + 1) * (H + 1) : ℕ) : ℝ) + J * f.natDegree * Real.log (1 + W) := by
        gcongr

end w439130.w859866.w451509
