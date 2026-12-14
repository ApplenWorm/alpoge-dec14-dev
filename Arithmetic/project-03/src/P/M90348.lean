import Mathlib.LinearAlgebra.Lagrange
import P.M07896
import P.M12819
import P.M52950
import P.M99087

noncomputable section

namespace w439130.v447140.v204334

open w439130.v447140.v804606 Polynomial

private theorem w977273 : Real.log 2 ≤ 1 :=
  Real.log_two_lt_d9.le.trans (by norm_num)

private theorem w857998 {K : Type} [Field K] [NumberField K] (z : ℤ) :
    w321066 (z : K) ≤ |(z : ℝ)| := by
  have h1 := (w317386 K).2.2.2.1 z
  have h2 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < |(z : ℝ)| + 1)
  linarith

private theorem w061102 {K : Type} [Field K] [NumberField K] (m : ℕ) :
    w321066 (m : K) ≤ m := by
  have h := w857998 (K := K) (m : ℤ)
  simpa using h

private theorem w300705 {K : Type} [Field K] [NumberField K] (m : ℕ) :
    w321066 (-(m : K)) ≤ m := by
  have h := w857998 (K := K) (-(m : ℤ))
  simpa using h

private theorem w706774 {K : Type} [Field K] [NumberField K] (a b : K) :
    w321066 (a * b) ≤ w321066 a + w321066 b :=
  (w930033 w070094 K a b).1

private theorem w223820 {K : Type} [Field K] [NumberField K] (a b : K) :
    w321066 (a + b) ≤ w321066 a + w321066 b + Real.log 2 :=
  (w930033 w070094 K a b).2

private theorem w576027 {K : Type} [Field K] [NumberField K] (a : K) (l : ℕ) :
    w321066 (a ^ l) = l * w321066 a := by
  have h := w326956 w070094 K a (l : ℤ)
  simpa using h

private theorem w080214 {K : Type} [Field K] [NumberField K] (a : K) :
    w321066 a⁻¹ = w321066 a := by
  simpa using w326956 w070094 K a (-1)

def v840000 (E h n : ℕ) : ℕ := (E + 1) * (h + E * n + 1)

theorem w222492 {K : Type} [Field K] [NumberField K] {p : K[X]} {E h n j : ℕ}
    (w795580 : p.natDegree ≤ E) (hh : ∀ l, w321066 (p.coeff l) ≤ h) (hj : j ≤ n) :
    w321066 (p.eval (j : K)) ≤ v840000 E h n := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le w795580)]
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  have w220495 : ∀ l ∈ Finset.range (E + 1),
      w321066 (p.coeff l * (j : K) ^ l) ≤ (h : ℝ) + E * n := by
    intro l hl
    have hl' : (l : ℝ) ≤ E := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have h1 := w706774 (p.coeff l) ((j : K) ^ l)
    rw [w576027] at h1
    have h2 := w061102 (K := K) j
    have h3 : (l : ℝ) * w321066 (j : K) ≤ E * n :=
      mul_le_mul hl' (h2.trans hj') ((w317386 K).2.2.1 _) (Nat.cast_nonneg E)
    linarith [hh l]
  have hsum := (w317386 K).1 ℕ (Finset.range (E + 1))
    (fun l => p.coeff l * (j : K) ^ l)
  have hle := Finset.sum_le_sum w220495
  beta_reduce at hsum hle
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle hsum
  have w463900 : ((E : ℝ) + 1) * Real.log 2 ≤ (E : ℝ) + 1 :=
    mul_le_of_le_one_right (by positivity) w977273
  unfold v840000
  push_cast at hle hsum ⊢
  linarith

private theorem w384063 {K : Type} [Field K] [NumberField K]
    (n : ℕ) (S : Finset ℕ) :
    (∀ l ∈ S, l ≤ n) → ∀ t, w321066 ((∏ l ∈ S, (X - C (l : K))).coeff t) ≤
      3 ^ S.card * ((n : ℝ) + 1) := by
  have h0 : w321066 (0 : K) ≤ 0 := by
    simpa using (w317386 K).1 Unit ∅ fun _ => (0 : K)
  induction S using Finset.induction_on with
  | empty =>
    intro _ t
    have h1 : w321066 (1 : K) ≤ 0 := by
      simpa using (w317386 K).2.1 Unit ∅ fun _ => (0 : K)
    have hn : (0 : ℝ) ≤ 3 ^ (∅ : Finset ℕ).card * ((n : ℝ) + 1) := by positivity
    rw [Finset.prod_empty, coeff_one]
    split_ifs
    · linarith
    · linarith
  | insert a S ha ih =>
    intro hS t
    have hS' : ∀ l ∈ S, l ≤ n := fun l hl => hS l (Finset.mem_insert_of_mem hl)
    have han : (a : ℝ) ≤ n := by exact_mod_cast hS a (Finset.mem_insert_self a S)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    have hF : 0 ≤ (3 : ℝ) ^ S.card * ((n : ℝ) + 1) := by positivity
    have w203289 : (n : ℝ) + 1 ≤ 3 ^ S.card * ((n : ℝ) + 1) :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    have w940141 : w321066 ((X * ∏ l ∈ S, (X - C (l : K))).coeff t) ≤
        3 ^ S.card * ((n : ℝ) + 1) := by
      cases t with
      | zero => rw [coeff_X_mul_zero]; exact h0.trans hF
      | succ t => rw [coeff_X_mul]; exact ih hS' t
    have w734129 : ((X - C (a : K)) * ∏ l ∈ S, (X - C (l : K))).coeff t =
        (X * ∏ l ∈ S, (X - C (l : K))).coeff t +
          (-(a : K)) * (∏ l ∈ S, (X - C (l : K))).coeff t := by
      rw [sub_mul, coeff_sub, coeff_C_mul]
      ring
    rw [w734129]
    have h1 := w223820 ((X * ∏ l ∈ S, (X - C (l : K))).coeff t)
      ((-(a : K)) * (∏ l ∈ S, (X - C (l : K))).coeff t)
    have h2 := w706774 (-(a : K)) ((∏ l ∈ S, (X - C (l : K))).coeff t)
    have h3 := w300705 (K := K) a
    have h4 := ih hS' t
    have w463900 := w977273
    linarith

def w758756 (n H : ℕ) : ℕ :=
  (n + 1) * (H + (n + 1) * n + 3 ^ (n + 1) * (n + 1) + 1)

theorem w726501 {K : Type} [Field K] [NumberField K] {q : K[X]} {n H : ℕ}
    (w795580 : q.natDegree ≤ n) (w107972 : ∀ j ≤ n, w321066 (q.eval (j : K)) ≤ H) (t : ℕ) :
    w321066 (q.coeff t) ≤ w758756 n H := by
  classical
  have hinj : Set.InjOn (fun j : ℕ => (j : K)) (Finset.range (n + 1) : Set ℕ) :=
    fun a _ b _ hab => Nat.cast_injective hab
  have w237745 : q.degree < (Finset.range (n + 1)).card := by
    rw [Finset.card_range, degree_lt_iff_coeff_zero]
    intro m hm
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hq := Lagrange.eq_interpolate hinj w237745
  have hbasis : ∀ j, Lagrange.basis (Finset.range (n + 1)) (fun j : ℕ => (j : K)) j =
      C (∏ l ∈ (Finset.range (n + 1)).erase j, ((j : K) - l)⁻¹) *
        ∏ l ∈ (Finset.range (n + 1)).erase j, (X - C (l : K)) := by
    intro j
    simp only [Lagrange.basis, Lagrange.basisDivisor, Finset.prod_mul_distrib, map_prod]
  have hcoeff : q.coeff t = ∑ j ∈ Finset.range (n + 1), q.eval (j : K) *
      ((∏ l ∈ (Finset.range (n + 1)).erase j, ((j : K) - l)⁻¹) *
        (∏ l ∈ (Finset.range (n + 1)).erase j, (X - C (l : K))).coeff t) := by
    conv_lhs => rw [hq]
    rw [Lagrange.interpolate_apply, finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hbasis j, coeff_C_mul, coeff_C_mul]
  rw [hcoeff]
  have w220495 : ∀ j ∈ Finset.range (n + 1), w321066 (q.eval (j : K) *
      ((∏ l ∈ (Finset.range (n + 1)).erase j, ((j : K) - l)⁻¹) *
        (∏ l ∈ (Finset.range (n + 1)).erase j, (X - C (l : K))).coeff t)) ≤
      (H : ℝ) + (n + 1) * n + 3 ^ (n + 1) * (n + 1) := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast hjn
    have hmem : ∀ l ∈ (Finset.range (n + 1)).erase j, l ≤ n := fun l hl =>
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hl))
    have hcard : ((Finset.range (n + 1)).erase j).card ≤ n + 1 :=
      Finset.card_erase_le.trans (Finset.card_range _).le
    have w439582 : (((Finset.range (n + 1)).erase j).card : ℝ) ≤ n + 1 := by exact_mod_cast hcard
    have hc : w321066 (∏ l ∈ (Finset.range (n + 1)).erase j, ((j : K) - l)⁻¹) ≤
        (n + 1) * n := by
      have hp := (w317386 K).2.1 ℕ ((Finset.range (n + 1)).erase j)
        (fun l => ((j : K) - l)⁻¹)
      have hl : ∀ l ∈ (Finset.range (n + 1)).erase j, w321066 (((j : K) - l)⁻¹) ≤ n := by
        intro l hl
        rw [w080214]
        have h1 := w857998 (K := K) ((j : ℤ) - l)
        push_cast at h1
        have hl' : (l : ℝ) ≤ n := by exact_mod_cast hmem l hl
        have hab : |(j : ℝ) - l| ≤ n :=
          abs_sub_le_iff.mpr ⟨by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)],
            by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]⟩
        linarith
      have w344415 := Finset.sum_le_sum hl
      beta_reduce at hp w344415
      rw [Finset.sum_const, nsmul_eq_mul] at w344415
      have h3 : (((Finset.range (n + 1)).erase j).card : ℝ) * n ≤ (n + 1) * n :=
        mul_le_mul_of_nonneg_right w439582 (Nat.cast_nonneg n)
      linarith
    have hP := w384063 (K := K) n ((Finset.range (n + 1)).erase j)
      hmem t
    have w462571 : (3 : ℝ) ^ ((Finset.range (n + 1)).erase j).card ≤ 3 ^ (n + 1) :=
      pow_le_pow_right₀ (by norm_num) hcard
    have hP' : w321066 ((∏ l ∈ (Finset.range (n + 1)).erase j, (X - C (l : K))).coeff t) ≤
        3 ^ (n + 1) * ((n : ℝ) + 1) :=
      hP.trans (mul_le_mul_of_nonneg_right w462571 (by positivity))
    have h1 := w706774 (q.eval (j : K))
      ((∏ l ∈ (Finset.range (n + 1)).erase j, ((j : K) - l)⁻¹) *
        (∏ l ∈ (Finset.range (n + 1)).erase j, (X - C (l : K))).coeff t)
    have h2 := w706774 (∏ l ∈ (Finset.range (n + 1)).erase j, ((j : K) - l)⁻¹)
      ((∏ l ∈ (Finset.range (n + 1)).erase j, (X - C (l : K))).coeff t)
    have h3 := w107972 j hjn
    linarith
  have hsum := (w317386 K).1 ℕ (Finset.range (n + 1)) (fun j => q.eval (j : K) *
      ((∏ l ∈ (Finset.range (n + 1)).erase j, ((j : K) - l)⁻¹) *
        (∏ l ∈ (Finset.range (n + 1)).erase j, (X - C (l : K))).coeff t))
  have hle := Finset.sum_le_sum w220495
  beta_reduce at hsum hle
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle hsum
  have w463900 : ((n : ℝ) + 1) * Real.log 2 ≤ (n : ℝ) + 1 :=
    mul_le_of_le_one_right (by positivity) w977273
  unfold w758756
  push_cast at hle hsum ⊢
  linarith

end w439130.v447140.v204334
