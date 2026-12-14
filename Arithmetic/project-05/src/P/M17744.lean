module
public import P.M76318
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

noncomputable section

namespace w387988.w703637

open Polynomial Finset

private def w203852 {n : ℕ} (e : ℕ) (s : Fin n →₀ ℕ) : ℕ :=
  ∑ i : Fin n, s i * (e + 1) ^ (i : ℕ)

private def w566410 {n : ℕ} (e : ℕ) : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℤ[X] :=
  MvPolynomial.aeval fun i : Fin n => (X : ℤ[X]) ^ ((e + 1) ^ (i : ℕ))

private lemma w864225 {n e : ℕ} {s : Fin n →₀ ℕ} (h : ∀ i, s i ≤ e) :
    w203852 e s < (e + 1) ^ n := by
  let f : Fin n → Fin (e + 1) := fun i => ⟨s i, Nat.lt_succ_of_le (h i)⟩
  have hf := (finFunctionFinEquiv f).isLt
  rw [finFunctionFinEquiv_apply] at hf
  exact hf

private lemma w312653 {n e : ℕ} {s t : Fin n →₀ ℕ} (hs : ∀ i, s i ≤ e)
    (ht : ∀ i, t i ≤ e) (hst : w203852 e s = w203852 e t) : s = t := by
  let f : Fin n → Fin (e + 1) := fun i => ⟨s i, Nat.lt_succ_of_le (hs i)⟩
  let g : Fin n → Fin (e + 1) := fun i => ⟨t i, Nat.lt_succ_of_le (ht i)⟩
  have hfg : finFunctionFinEquiv f = finFunctionFinEquiv g := by
    apply Fin.ext
    rw [finFunctionFinEquiv_apply, finFunctionFinEquiv_apply]
    exact hst
  have := finFunctionFinEquiv.injective hfg
  ext i
  exact congrArg Fin.val (congrFun this i)

private lemma w830827 {n e : ℕ} {P : MvPolynomial (Fin n) ℤ}
    (hP : P.totalDegree ≤ e) {s : Fin n →₀ ℕ} (hs : s ∈ P.support) (i : Fin n) : s i ≤ e :=
  calc s i ≤ ∑ j, s j := Finset.single_le_sum (fun j _ => Nat.zero_le (s j)) (mem_univ i)
    _ = s.sum fun _ m => m := (Finsupp.sum_fintype s (fun _ m => m) fun _ => rfl).symm
    _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hs
    _ ≤ e := hP

private lemma w928047 {n : ℕ} (e : ℕ) (s : Fin n →₀ ℕ) (c : ℤ) :
    w566410 e (MvPolynomial.monomial s c) = C c * X ^ w203852 e s := by
  have w728137 : ∏ i : Fin n, ((X : ℤ[X]) ^ ((e + 1) ^ (i : ℕ))) ^ (s i) =
      X ^ w203852 e s := by
    rw [w203852, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, mul_comm]
  rw [w566410, MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), w728137, Polynomial.algebraMap_eq]

private lemma w367350 {n : ℕ} (e : ℕ) (P : MvPolynomial (Fin n) ℤ) :
    w566410 e P =
      ∑ s ∈ P.support, C (P.coeff s) * X ^ w203852 e s := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun s _ => w928047 e s (P.coeff s)

private lemma w688061 {n : ℕ} (e : ℕ) (P : MvPolynomial (Fin n) ℤ) (k : ℕ) :
    (w566410 e P).coeff k =
      ∑ s ∈ P.support, if k = w203852 e s then P.coeff s else 0 := by
  rw [w367350, Polynomial.finsetSum_coeff]
  exact Finset.sum_congr rfl fun s _ => coeff_C_mul_X_pow _ _ _

private lemma w805909 {n e : ℕ} {P : MvPolynomial (Fin n) ℤ}
    (hP : P.totalDegree ≤ e) {s : Fin n →₀ ℕ} (hs : s ∈ P.support) :
    (w566410 e P).coeff (w203852 e s) = P.coeff s := by
  rw [w688061, Finset.sum_eq_single s]
  · exact ite_eq_left_iff.2 fun h => absurd rfl h
  · intro t ht w082701
    refine ite_eq_right_iff.2 fun h => absurd ?_ w082701
    exact (w312653 (w830827 hP hs)
      (w830827 hP ht) h).symm
  · intro h
    exact absurd hs h

private lemma w398004 {n e : ℕ} {P : MvPolynomial (Fin n) ℤ} {k : ℕ}
    (hk : ∀ s ∈ P.support, w203852 e s ≠ k) : (w566410 e P).coeff k = 0 := by
  rw [w688061]
  exact Finset.sum_eq_zero fun s hs => ite_eq_right_iff.2 fun h => absurd h.symm (hk s hs)

private lemma w524707 {n e H : ℕ} {P : MvPolynomial (Fin n) ℤ}
    (hP : P.totalDegree ≤ e) (hH : ∀ s, |P.coeff s| ≤ (H : ℤ)) (k : ℕ) :
    |(w566410 e P).coeff k| ≤ (H : ℤ) := by
  by_cases h : ∃ s ∈ P.support, w203852 e s = k
  · obtain ⟨s, hs, rfl⟩ := h
    rw [w805909 hP hs]
    exact hH s
  · push Not at h
    rw [w398004 h, abs_zero]
    exact Int.natCast_nonneg H

private lemma w994231 {n e : ℕ} {P : MvPolynomial (Fin n) ℤ}
    (hP : P.totalDegree ≤ e) : (w566410 e P).natDegree < (e + 1) ^ n := by
  have hpos : 0 < (e + 1) ^ n := by positivity
  have hle : (w566410 e P).natDegree ≤ (e + 1) ^ n - 1 := by
    rw [w367350]
    refine natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans
      (Nat.le_sub_one_of_lt (w864225 (w830827 hP hs)))
  omega

private lemma w097346 {n e : ℕ} {P : MvPolynomial (Fin n) ℤ} (hP0 : P ≠ 0)
    (hP : P.totalDegree ≤ e) : w566410 e P ≠ 0 := by
  obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.1 hP0
  intro h
  have := w805909 hP (MvPolynomial.mem_support_iff.2 hs)
  rw [h, Polynomial.coeff_zero] at this
  exact hs this.symm

theorem w036784 : w836877 := by
  intro n F A B e H hF hF0 hsize
  obtain ⟨w795580, hcoeff⟩ := hsize
  subst hF
  have hA : A ≠ 0 := left_ne_zero_of_mul hF0
  have hB : B ≠ 0 := right_ne_zero_of_mul hF0
  have w648370 := MvPolynomial.totalDegree_mul_of_isDomain hA hB
  have w190548 : A.totalDegree ≤ e := by omega
  have hBe : B.totalDegree ≤ e := by omega
  refine ⟨w190548, fun s => ?_⟩
  by_cases hs : s ∈ A.support
  swap
  · rw [MvPolynomial.notMem_support_iff.1 hs, abs_zero]
    exact Int.natCast_nonneg _
  set f := (w566410 e (A * B)).map (Int.castRingHom ℂ) with hf
  set g := (w566410 e A).map (Int.castRingHom ℂ) with hg
  set h := (w566410 e B).map (Int.castRingHom ℂ) with hh
  have w634207 : f = g * h := by rw [hf, hg, hh, map_mul, Polynomial.map_mul]
  have hinj : Function.Injective (Int.castRingHom ℂ) := fun a b hab => by
    simpa using hab
  have w420040 : 1 ≤ h.mahlerMeasure := by
    refine one_le_mahlerMeasure_of_one_le_norm_leadingCoeff ?_
    have hlc : (w566410 e B).leadingCoeff ≠ 0 :=
      leadingCoeff_ne_zero.2 (w097346 hB hBe)
    have h1 : (1 : ℤ) ≤ |(w566410 e B).leadingCoeff| := Int.one_le_abs hlc
    rw [hh, leadingCoeff_map_of_injective hinj, eq_intCast, Complex.norm_intCast]
    exact_mod_cast h1
  have w970366 : g.coeff (w203852 e s) = (A.coeff s : ℂ) := by
    rw [hg, Polynomial.coeff_map, w805909 w190548 hs, eq_intCast]
  have w192123 : g.natDegree < (e + 1) ^ n :=
    (natDegree_map_le).trans_lt (w994231 w190548)
  have w547617 : f.natDegree < (e + 1) ^ n :=
    (natDegree_map_le).trans_lt (w994231 w795580)
  have w689284 : ((g.natDegree.choose (w203852 e s) : ℕ) : ℝ) ≤ 2 ^ ((e + 1) ^ n) := by
    have : g.natDegree.choose (w203852 e s) ≤ 2 ^ ((e + 1) ^ n) :=
      (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos w192123.le)
    exact_mod_cast this
  have hM : f.mahlerMeasure ≤ (e + 1) ^ n * (H : ℝ) := by
    refine (mahlerMeasure_le_sum_norm_coeff f).trans ?_
    rw [Polynomial.sum_def]
    calc ∑ k ∈ f.support, ‖f.coeff k‖ ≤ ∑ k ∈ range ((e + 1) ^ n), ‖f.coeff k‖ :=
          sum_le_sum_of_subset_of_nonneg (supp_subset_range w547617) fun _ _ _ => norm_nonneg _
      _ ≤ ∑ _k ∈ range ((e + 1) ^ n), (H : ℝ) := by
          refine sum_le_sum fun k _ => ?_
          have hk := w524707 w795580 hcoeff k
          rw [hf, Polynomial.coeff_map, eq_intCast, Complex.norm_intCast]
          exact_mod_cast hk
      _ = (e + 1) ^ n * (H : ℝ) := by simp
  have key : (|A.coeff s| : ℝ) ≤ 2 ^ ((e + 1) ^ n) * ((e + 1) ^ n * H) :=
    calc (|A.coeff s| : ℝ) = ‖g.coeff (w203852 e s)‖ := by
          rw [w970366, Complex.norm_intCast]
      _ ≤ g.natDegree.choose (w203852 e s) * (g * h).mahlerMeasure :=
          norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure _ _ _ w420040
      _ ≤ 2 ^ ((e + 1) ^ n) * ((e + 1) ^ n * H) := by
          rw [← w634207]
          exact mul_le_mul w689284 hM (mahlerMeasure_nonneg _) (by positivity)
  unfold w924002
  exact_mod_cast key

end w387988.w703637
