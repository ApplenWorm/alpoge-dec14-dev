import Mathlib
import P.M33870
import P.M62015
import P.M58045
import P.M71685
import P.M07227
import P.M67782
import P.M21611
import P.M36718
import P.M86167
import P.M95318
import P.M53053

namespace v648205
namespace w636409

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

private theorem w802397 (v : HeightOneSpectrum (𝓞 K)) :
    0 ≤ Real.log (Ideal.absNorm v.asIdeal) := Real.log_natCast_nonneg _

private theorem w411799 (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  obtain ⟨p, f, hp, hf, he⟩ := v481545.w732175 v
  rw [he]
  exact le_trans hp.two_le (Nat.le_self_pow (by omega) p)

private theorem w796321 {X : Type} [AddCommMonoid X] (a n : ℕ) (h : n < a)
    (f : ℕ → X) : ∑ k ∈ Finset.Icc 1 n, (if a ^ k = n then f k else 0) = 0 := by
  refine Finset.sum_eq_zero fun k hk => if_neg ?_
  have w578897 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
  have : a ≤ a ^ k := Nat.le_self_pow w578897 a
  omega

private theorem w740357 {X : Type} [AddCommMonoid X] (n M : ℕ) (w715728 : n ≤ M)
    (f : HeightOneSpectrum (𝓞 K) → ℕ → X) (s : Finset (HeightOneSpectrum (𝓞 K)))
    (hs : ∀ v : HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ≤ M → v ∈ s) :
    ∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
      (if Ideal.absNorm v.asIdeal ^ k = n then f v k else 0) =
    ∑ v ∈ s, ∑ k ∈ Finset.Icc 1 n, (if Ideal.absNorm v.asIdeal ^ k = n then f v k else 0) := by
  apply finsum_eq_sum_of_support_subset
  intro v w573381
  rw [Function.mem_support] at w573381
  by_contra hvs
  apply w573381
  apply w796321
  by_contra h
  exact hvs (hs v (by omega))

open scoped Classical in
private theorem w848928 (σ : Gal(L/K)) (n M : ℕ) (w715728 : n ≤ M)
    (s : Finset (HeightOneSpectrum (𝓞 K)))
    (hs : ∀ v : HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ≤ M → v ∈ s) :
    w294454 σ n = ∑ v ∈ s, ∑ k ∈ Finset.Icc 1 n, (if Ideal.absNorm v.asIdeal ^ k = n then
      (if ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ w698405 τ then Real.log (Ideal.absNorm v.asIdeal)
        else 0) else 0) := by
  unfold w294454
  simp only [ite_and]
  exact w740357 n M w715728 _ s hs

open scoped Classical in
private theorem w225877 (hr : w590000) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (v : HeightOneSpectrum (𝓞 K)) (n k : ℕ) (hk : 1 ≤ k) :
    (if Ideal.absNorm v.asIdeal ^ k = n then
        (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * w154636 hr σ v k else 0).im = 0 ∧
    (Nat.card Gal(L/K) : ℝ) * (if Ideal.absNorm v.asIdeal ^ k = n then
      (if ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ w698405 τ then Real.log (Ideal.absNorm v.asIdeal)
        else 0) else 0) ≤
      (if Ideal.absNorm v.asIdeal ^ k = n then
        (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * w154636 hr σ v k else 0).re ∧
    (if Ideal.absNorm v.asIdeal ^ k = n then
        (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * w154636 hr σ v k else 0).re -
      (Nat.card Gal(L/K) : ℝ) * (if Ideal.absNorm v.asIdeal ^ k = n then
      (if ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ w698405 τ then Real.log (Ideal.absNorm v.asIdeal)
        else 0) else 0) ≤
      (if v ∈ w133686 K L then (if Ideal.absNorm v.asIdeal ^ k = n then
        (Nat.card Gal(L/K) : ℝ) / 2 * Real.log (Ideal.absNorm v.asIdeal) else 0) else 0) := by
  have hl := w802397 v
  by_cases w573381 : v ∈ w133686 K L
  · have hc : ¬ ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ w698405 τ :=
      fun ⟨τ, _, hτ⟩ => w419498 w573381 τ hτ
    obtain ⟨h1, h2, h3⟩ := w590750 hr hab σ v hk w573381
    rw [if_pos w573381, if_neg hc]
    split_ifs with hn
    · rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, h1]
      refine ⟨by ring, by simpa using mul_nonneg hl h2, ?_⟩
      nlinarith [mul_le_mul_of_nonneg_left h3 hl]
    · simp
  · rw [w826633 hr hab σ v hk w573381, if_neg w573381]
    split_ifs with hn hc
    · rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      simp only [Complex.natCast_re, Complex.natCast_im]
      refine ⟨by ring, by rw [mul_comm], by rw [mul_comm]; simp⟩
    · simp
    · simp

theorem w371057 (hr : w590000) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (n : ℕ) : (w450570 hr σ n).im = 0 := by
  classical
  have hs : ∀ v : HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ≤ n →
      v ∈ (v481545.w919143 (K := K) n).toFinset :=
    fun v w573381 => (v481545.w919143 (K := K) n).mem_toFinset.mpr w573381
  rw [w668361, w740357 n n le_rfl
    (fun v k => (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * w154636 hr σ v k) _ hs,
    Complex.im_sum]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [Complex.im_sum]
  refine Finset.sum_eq_zero fun k hk => ?_
  exact (w225877 hr hab σ v n k (Finset.mem_Icc.mp hk).1).1

theorem w713972 (hr : w590000) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (n : ℕ) :
    (Nat.card Gal(L/K) : ℝ) * w294454 σ n ≤ (w450570 hr σ n).re := by
  classical
  have hs : ∀ v : HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ≤ n →
      v ∈ (v481545.w919143 (K := K) n).toFinset :=
    fun v w573381 => (v481545.w919143 (K := K) n).mem_toFinset.mpr w573381
  rw [w668361, w740357 n n le_rfl
    (fun v k => (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * w154636 hr σ v k) _ hs,
    w848928 σ n n le_rfl _ hs, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  exact (w225877 hr hab σ v n k (Finset.mem_Icc.mp hk).1).2.1

theorem w530501 (hr : w590000) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (x : ℝ) (hx : 2 ≤ x) :
    ∑ n ∈ Finset.Iic ⌊x⌋₊, ((w450570 hr σ n).re - (Nat.card Gal(L/K) : ℝ) * w294454 σ n) ≤
      2 * w025156 L * Real.log x := by
  classical
  set N := ⌊x⌋₊ with w902749
  set g : ℝ := (Nat.card Gal(L/K) : ℝ) with w799495
  set R' := (w194953 (K := K) (L := L)).toFinset with hR'
  set U := (v481545.w919143 (K := K) N).toFinset ∪ R' with hU
  have hsU : ∀ v : HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ≤ N → v ∈ U :=
    fun v w573381 => Finset.mem_union_left _ ((v481545.w919143 (K := K) N).mem_toFinset.mpr w573381)
  have w424931 : ∀ n ∈ Finset.Iic N, (w450570 hr σ n).re - g * w294454 σ n ≤
      ∑ v ∈ U, ∑ k ∈ Finset.Icc 1 n, (if v ∈ w133686 K L then
        (if Ideal.absNorm v.asIdeal ^ k = n then
          g / 2 * Real.log (Ideal.absNorm v.asIdeal) else 0) else 0) := by
    intro n hn
    have hnN : n ≤ N := Finset.mem_Iic.mp hn
    rw [w668361, w740357 n N hnN
      (fun v k => (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * w154636 hr σ v k) _ hsU,
      w848928 σ n N hnN _ hsU, Finset.mul_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [Finset.mul_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    exact (w225877 hr hab σ v n k (Finset.mem_Icc.mp hk).1).2.2
  have w494584 : U.filter (· ∈ w133686 K L) = R' := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_union, Set.Finite.mem_toFinset, U, R']
    tauto
  have hg : 0 < g := by
    rw [w799495]; exact_mod_cast Nat.card_pos
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hN2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have w374197 : (N : ℝ) ≤ x := Nat.floor_le hx0
  have w128625 : (0 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  have w160814 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have w068346 : Real.log N ≤ Real.log x := Real.log_le_log w128625 w374197
  have hD : 0 ≤ w025156 L := w425606 L
  have w667311 : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hcard : (R'.card : ℝ) * Real.log 2 ≤ 2 / g * w025156 L := by
    calc (R'.card : ℝ) * Real.log 2 = ∑ v ∈ R', Real.log 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ R', Real.log (Ideal.absNorm v.asIdeal) := by
          refine Finset.sum_le_sum fun v _ => Real.log_le_log (by norm_num) ?_
          exact_mod_cast w411799 v
      _ = ∑ᶠ v ∈ w133686 K L, Real.log (Ideal.absNorm v.asIdeal) :=
          (finsum_mem_eq_finite_toFinset_sum _ w194953).symm
      _ ≤ 2 / g * w025156 L := w097196
  have h3 : (R'.card : ℝ) * Real.log 2 * g ≤ 2 * w025156 L := by
    have e : 2 / g * w025156 L * g = 2 * w025156 L := by field_simp
    calc (R'.card : ℝ) * Real.log 2 * g ≤ 2 / g * w025156 L * g :=
          mul_le_mul_of_nonneg_right hcard hg.le
      _ = 2 * w025156 L := e
  calc ∑ n ∈ Finset.Iic N, ((w450570 hr σ n).re - g * w294454 σ n)
      ≤ ∑ n ∈ Finset.Iic N, ∑ v ∈ U, ∑ k ∈ Finset.Icc 1 n, (if v ∈ w133686 K L then
        (if Ideal.absNorm v.asIdeal ^ k = n then
          g / 2 * Real.log (Ideal.absNorm v.asIdeal) else 0) else 0) :=
        Finset.sum_le_sum w424931
    _ = ∑ v ∈ U, ∑ n ∈ Finset.Iic N, ∑ k ∈ Finset.Icc 1 n, (if v ∈ w133686 K L then
        (if Ideal.absNorm v.asIdeal ^ k = n then
          g / 2 * Real.log (Ideal.absNorm v.asIdeal) else 0) else 0) := Finset.sum_comm
    _ = ∑ v ∈ U, (if v ∈ w133686 K L then g / 2 * ∑ n ∈ Finset.Iic N, ∑ k ∈ Finset.Icc 1 n,
        (if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0)
        else 0) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs with w573381
        · simp only [Finset.mul_sum, mul_ite, mul_zero]
        · simp
    _ = ∑ v ∈ R', g / 2 * ∑ n ∈ Finset.Iic N, ∑ k ∈ Finset.Icc 1 n,
        (if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0) := by
        rw [← Finset.sum_filter, w494584]
    _ ≤ ∑ v ∈ R', g / 2 * Real.log N := by
        refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact w676478 _ N (w411799 v)
    _ = (R'.card : ℝ) * (g / 2 * Real.log N) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (R'.card : ℝ) * g * Real.log N * (1 / 2) := by ring
    _ ≤ (R'.card : ℝ) * g * Real.log N * Real.log 2 :=
        mul_le_mul_of_nonneg_left w667311 (by positivity)
    _ = ((R'.card : ℝ) * Real.log 2 * g) * Real.log N := by ring
    _ ≤ (2 * w025156 L) * Real.log N := mul_le_mul_of_nonneg_right h3 w160814
    _ ≤ 2 * w025156 L * Real.log x := mul_le_mul_of_nonneg_left w068346 (by positivity)

end

end w636409
end v648205
