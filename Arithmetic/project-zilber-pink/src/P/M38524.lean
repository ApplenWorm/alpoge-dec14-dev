import Mathlib
import P.M83831
import P.M51396
import P.M40516
import P.M13195
import P.M22227

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692.GL.w945594

noncomputable section

open Filter Topology w211692.F w211692.GL

def w708367 (ε : ℝ) : ℝ := 1 / (ε * Real.log 2) + 1

theorem w879248 (ε : ℝ) (hε : 0 < ε) : 1 ≤ w708367 ε := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have : 0 < 1 / (ε * Real.log 2) := one_div_pos.mpr (mul_pos hε hL)
  unfold w708367
  linarith

theorem w966208 (ε : ℝ) (hε : 0 < ε) (p : ℕ) (hp : 2 ≤ p) (k : ℕ) :
    ((k : ℝ) + 1) ≤ w708367 ε * ((p : ℝ) ^ ε) ^ k := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have w454922 : 0 < ε * Real.log 2 := mul_pos hε hL
  have h2 : (2 : ℝ) ^ ε ≤ (p : ℝ) ^ ε :=
    Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp) hε.le
  have h3 : 1 + ε * Real.log 2 ≤ (2 : ℝ) ^ ε := by
    have e : Real.log 2 * ε = ε * Real.log 2 := mul_comm _ _
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), e]
    linarith [Real.add_one_le_exp (ε * Real.log 2)]
  have h4 : (1 + ε * Real.log 2) ^ k ≤ ((p : ℝ) ^ ε) ^ k :=
    pow_le_pow_left₀ (by linarith) (h3.trans h2) k
  have h5 : 1 + (k : ℝ) * (ε * Real.log 2) ≤ (1 + ε * Real.log 2) ^ k :=
    one_add_mul_le_pow (by linarith) k
  have w911673 : (1 / (ε * Real.log 2)) * ((k : ℝ) * (ε * Real.log 2)) = k := by
    field_simp
  have hB : 0 ≤ w708367 ε := (zero_le_one.trans (w879248 ε hε))
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h7 : 0 ≤ (k : ℝ) * (ε * Real.log 2) := mul_nonneg hk w454922.le
  have w376869 : 0 < 1 / (ε * Real.log 2) := one_div_pos.mpr w454922
  calc ((k : ℝ) + 1) ≤ w708367 ε * (1 + (k : ℝ) * (ε * Real.log 2)) := by
        have e : w708367 ε * (1 + (k : ℝ) * (ε * Real.log 2)) =
            1 / (ε * Real.log 2) + (1 / (ε * Real.log 2)) * ((k : ℝ) * (ε * Real.log 2)) + 1 +
              (k : ℝ) * (ε * Real.log 2) := by
          unfold w708367; ring
        rw [e, w911673]
        linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (h5.trans h4) hB

theorem w441686 (ε : ℝ) (hε : 0 < ε) (M : ℕ) (hM : ∀ p : ℕ, M ≤ p → 2 ≤ (p : ℝ) ^ ε)
    (p : ℕ) (hp : 2 ≤ p) (k : ℕ) :
    ((k : ℝ) + 1) ≤ (if p < M then w708367 ε else 1) * ((p : ℝ) ^ ε) ^ k := by
  split_ifs with h
  · exact w966208 ε hε p hp k
  · rw [one_mul]
    have h1 : ((k : ℝ) + 1) ≤ (2 : ℝ) ^ k := by
      have : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
      exact_mod_cast this
    exact h1.trans (pow_le_pow_left₀ (by norm_num) (hM p (not_lt.mp h)) k)

theorem w417136 (ε : ℝ) (hε : 0 < ε) :
    ∀ p : ℕ, ⌈(2 : ℝ) ^ (1 / ε)⌉₊ ≤ p → 2 ≤ (p : ℝ) ^ ε := by
  intro p hp
  have h1 : (2 : ℝ) ^ (1 / ε) ≤ p := (Nat.le_ceil _).trans (by exact_mod_cast hp)
  have h2 : ((2 : ℝ) ^ (1 / ε)) ^ ε ≤ (p : ℝ) ^ ε :=
    Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) h1 hε.le
  rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one] at h2
  exact h2

theorem w186251 : w211692.GL.w850929 := by
  intro ε hε
  refine ⟨w708367 ε ^ ⌈(2 : ℝ) ^ (1 / ε)⌉₊, fun N hN => ?_⟩
  have hM := w417136 ε hε
  have w595136 : N ≠ 0 := by omega
  have w728137 : ∏ p ∈ N.primeFactors, p ^ (N.factorization p) = N := by
    have h := Nat.prod_factorization_pow_eq_self w595136
    rw [Nat.prod_factorization_eq_prod_primeFactors] at h
    exact h
  have w271105 : (N : ℝ) ^ ε = ∏ p ∈ N.primeFactors, (((p : ℝ) ^ ε) ^ (N.factorization p)) := by
    have e : (N : ℝ) = ∏ p ∈ N.primeFactors, ((p : ℝ) ^ (N.factorization p)) := by
      exact_mod_cast w728137.symm
    rw [e, ← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg p), ← Real.rpow_mul_natCast (Nat.cast_nonneg p)]
    congr 1
    ring
  rw [Nat.card_divisors w595136, w271105]
  push_cast
  calc ∏ p ∈ N.primeFactors, ((N.factorization p : ℝ) + 1)
      ≤ ∏ p ∈ N.primeFactors,
          ((if p < ⌈(2 : ℝ) ^ (1 / ε)⌉₊ then w708367 ε else 1) * ((p : ℝ) ^ ε) ^ (N.factorization p)) :=
        Finset.prod_le_prod₀ (fun p _ => by positivity)
          (fun p hp => w441686 ε hε _ hM p (Nat.prime_of_mem_primeFactors hp).two_le _)
    _ = (∏ p ∈ N.primeFactors, (if p < ⌈(2 : ℝ) ^ (1 / ε)⌉₊ then w708367 ε else 1)) *
          ∏ p ∈ N.primeFactors, ((p : ℝ) ^ ε) ^ (N.factorization p) := Finset.prod_mul_distrib
    _ ≤ w708367 ε ^ ⌈(2 : ℝ) ^ (1 / ε)⌉₊ * ∏ p ∈ N.primeFactors, ((p : ℝ) ^ ε) ^ (N.factorization p) := by
        apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun p _ => by positivity)
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        apply pow_le_pow_right₀ (w879248 ε hε)
        calc (N.primeFactors.filter (fun p => p < ⌈(2 : ℝ) ^ (1 / ε)⌉₊)).card
            ≤ (Finset.range ⌈(2 : ℝ) ^ (1 / ε)⌉₊).card := by
              apply Finset.card_le_card
              intro p hp
              rw [Finset.mem_filter] at hp
              exact Finset.mem_range.mpr hp.2
          _ = ⌈(2 : ℝ) ^ (1 / ε)⌉₊ := Finset.card_range _

open Classical in
def w942963 (D : w704127) (T : ℕ → ℝ) (S : v623521 D.n 0) (Ti : Finset (Fin D.n)) : v623521 D.n 0 :=
  fun m => (S m).filter (fun x => ∀ i ∈ w744651 D, (3 * T m ^ 2 < (x.1 i).im ↔ i ∈ Ti))

open Classical in
theorem w526063 : w211692.GL.w847895 := by
  intro hP D T N S g w414016 w791431 w886819
  obtain ⟨Ti, S', hsub, w619423, hF⟩ := hP (X D.n 0) T w414016.1 S (Finset (Fin D.n))
    (fun Ti => w942963 D T S Ti) w886819
    (Filter.Eventually.of_forall fun m x hx =>
      ⟨(w744651 D).filter (fun i => 3 * T m ^ 2 < (x.1 i).im),
        Finset.mem_filter.mpr ⟨hx, fun i hi =>
          ⟨fun h => Finset.mem_filter.mpr ⟨hi, h⟩, fun h => (Finset.mem_filter.mp h).2⟩⟩⟩)
  refine ⟨S', Ti ∩ w744651 D, hsub, w619423, Finset.inter_subset_right,
    Filter.Eventually.of_forall fun m x hx i hi => ?_⟩
  have h0 : x ∈ w942963 D T S Ti m := hF m hx
  have h := (Finset.mem_filter.mp h0).2 i hi
  rw [h, Finset.mem_inter]
  exact ⟨fun h' => ⟨h', hi⟩, fun h' => h'.1⟩

theorem w888075 {n : ℕ} (g : w663326 n) (i : Fin n) (r s : Fin 2) :
    toR g i r s = ((g i r s : ℤ) : ℝ) := rfl

theorem w883004 {n : ℕ} (g : w663326 n) (i : Fin n) : (toR g i).det = (((g i).det : ℤ) : ℝ) := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two, w888075, w888075, w888075, w888075]
  push_cast
  ring

theorem w396607 {a b c d : ℝ} {z z' : ℂ}
    (h : (a : ℂ) * z' + (b : ℂ) = z * ((c : ℂ) * z' + (d : ℂ))) :
    z.im * ((c * z'.re + d) ^ 2 + (c * z'.im) ^ 2) = (a * d - b * c) * z'.im := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
    Complex.mul_im] at h1 h2
  linear_combination (c * z'.im) * h1 - (c * z'.re + d) * h2

theorem w661520 {z : ℂ} (h1 : |z.re| ≤ 1 / 2) (h2 : 1 ≤ ‖z‖) (h3 : 0 < z.im) : 4 / 5 ≤ z.im := by
  have e : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  have hn : 1 ≤ ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hr : z.re * z.re ≤ 1 / 4 := by
    have h0 := abs_nonneg z.re
    have e2 : |z.re| * |z.re| = z.re * z.re := abs_mul_abs_self z.re
    nlinarith
  nlinarith

theorem v743440 {a b c d T : ℝ} (ha : |a| ≤ T) (hb : |b| ≤ T) (hc : |c| ≤ T) (hd : |d| ≤ T) :
    a * d - b * c ≤ 2 * T ^ 2 := by
  have hT : 0 ≤ T := (abs_nonneg a).trans ha
  have h1 : a * d ≤ T * T :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul ha hd (abs_nonneg _) hT)
  have h2 : -(b * c) ≤ T * T :=
    (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul hb hc (abs_nonneg _) hT)
  nlinarith

theorem w380890 (k : ℤ) : (k : ℝ) = 0 ∨ 1 ≤ (k : ℝ) ^ 2 := by
  rcases eq_or_ne k 0 with h | h
  · left
    simp [h]
  · right
    have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs h
    have h2 : (1 : ℤ) ≤ k ^ 2 := by nlinarith [sq_abs k, abs_nonneg k]
    exact_mod_cast h2

theorem w675091 {a b c d T : ℝ} {z z' : ℂ} (hT : 1 ≤ T) (ha : |a| ≤ T) (hb : |b| ≤ T)
    (hc : |c| ≤ T) (hd : |d| ≤ T) (hci : c = 0 ∨ 1 ≤ c ^ 2) (w922698 : |z.re| ≤ 1 / 2)
    (hz2 : 1 ≤ ‖z‖) (hz3 : 0 < z.im) (hz' : 3 * T ^ 2 < z'.im)
    (h : (a : ℂ) * z' + (b : ℂ) = z * ((c : ℂ) * z' + (d : ℂ))) : c = 0 := by
  rcases hci with h0 | h1
  · exact h0
  exfalso
  have hk := w396607 h
  have hy := w661520 w922698 hz2 hz3
  have hΔ := v743440 ha hb hc hd
  have w944431 : 1 ≤ T ^ 2 := by nlinarith
  have w782155 : 0 < z'.im := by linarith
  have w573381 : z'.im ^ 2 ≤ (c * z'.im) ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg z'.im]
  have h3 : z.im * z'.im ^ 2 ≤ 2 * T ^ 2 * z'.im := by
    have h4 : z.im * z'.im ^ 2 ≤ z.im * ((c * z'.re + d) ^ 2 + (c * z'.im) ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (c * z'.re + d)]) hz3.le
    rw [hk] at h4
    exact h4.trans (mul_le_mul_of_nonneg_right hΔ w782155.le)
  have h4 : z.im * z'.im ≤ 2 * T ^ 2 := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hy w782155.le]

theorem w616348 {a b c d T : ℝ} {z : ℂ} (hT : 1 ≤ T) (ha : |a| ≤ T) (hb : |b| ≤ T)
    (hc : |c| ≤ T) (hd : |d| ≤ T) (hc1 : 1 ≤ c ^ 2) (hz3 : 0 < z.im)
    (h : (a : ℂ) * z + (b : ℂ) = z * ((c : ℂ) * z + (d : ℂ))) : z.im ≤ 3 * T ^ 2 := by
  have hk := w396607 h
  have hΔ := v743440 ha hb hc hd
  rw [mul_comm (a * d - b * c)] at hk
  have h1 : (c * z.re + d) ^ 2 + (c * z.im) ^ 2 = a * d - b * c := mul_left_cancel₀ hz3.ne' hk
  have h2 : z.im ^ 2 ≤ (c * z.im) ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg z.im]
  have h3 : z.im ^ 2 ≤ 2 * T ^ 2 := by nlinarith [sq_nonneg (c * z.re + d)]
  have w944431 : 1 ≤ T ^ 2 := by nlinarith
  nlinarith

theorem w308946 {a b c d T : ℝ} {z z' : ℂ} (hT : 3 ≤ T) (ha : |a| ≤ T) (hb : |b| ≤ T)
    (hc : |c| ≤ T) (hd : |d| ≤ T) (hci : c = 0 ∨ 1 ≤ c ^ 2) (hdi : d = 0 ∨ 1 ≤ d ^ 2)
    (w557112 : 0 < a * d - b * c) (w922698 : |z.re| ≤ 1 / 2) (hz3 : 0 < z.im) (w629595 : 4 / 5 ≤ z'.im)
    (hz' : z'.im ≤ 3 * T ^ 2)
    (h : (a : ℂ) * z' + (b : ℂ) = z * ((c : ℂ) * z' + (d : ℂ))) : ‖z‖ ≤ T ^ 6 := by
  have hk := w396607 h
  have hΔ := v743440 ha hb hc hd
  have w944431 : 1 ≤ T ^ 2 := by nlinarith
  have hy : z.im ≤ 6 * T ^ 4 := by
    rcases hci with h0 | h1
    · subst h0
      have w110546 : 1 ≤ d ^ 2 := by
        rcases hdi with h' | h'
        · subst h'
          simp at w557112
        · exact h'
      have e : z.im * d ^ 2 = (a * d - b * 0) * z'.im := by rw [← hk]; ring
      have ha' : z.im ≤ z.im * d ^ 2 := by nlinarith
      have hb' : (a * d - b * 0) * z'.im ≤ 2 * T ^ 2 * z'.im :=
        mul_le_mul_of_nonneg_right hΔ (by linarith)
      have hc' : 2 * T ^ 2 * z'.im ≤ 2 * T ^ 2 * (3 * T ^ 2) :=
        mul_le_mul_of_nonneg_left hz' (by positivity)
      nlinarith
    · have w782155 : 0 < z'.im := by linarith
      have w573381 : z'.im ^ 2 ≤ (c * z'.im) ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg z'.im]
      have h3 : z.im * z'.im ^ 2 ≤    2 * T ^ 2 * z'.im := by
        have h4 : z.im * z'.im ^ 2    ≤ z.im * ((c * z'.re + d) ^ 2 + (c * z'.im) ^ 2) :=
          mul_le_mul_of_nonneg_left   (by nlinarith [sq_nonneg (c * z'.re + d)]) hz3.le
        rw [hk] at h4
        exact h4.trans (mul_le_mul_of_nonneg_right hΔ w782155.le)
      have h4 : z.im * z'.im ≤ 2 *    T ^ 2 := by
        by_contra hcon
        rw [not_le] at hcon
        nlinarith
      have h5 : z.im * (4 / 5) ≤ z.im * z'.im := mul_le_mul_of_nonneg_left w629595 hz3.le
      nlinarith
  have w216720 : 1 ≤ T ^ 4 := by nlinarith
  have w911673 : 9 * T ^ 4 ≤ T ^ 6 := by
    have e : T ^ 6 = T ^ 2 * T ^ 4 := by ring
    rw [e]
    have w102513 : 9 ≤ T ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right w102513 (by positivity : (0 : ℝ) ≤ T ^ 4)]
  calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    _ ≤ 1 / 2 + 6 * T ^ 4 := by rw [abs_of_pos hz3]; linarith
    _ ≤ T ^ 6 := by linarith

theorem w768165 : w211692.GL.w404306 := by
  intro D T N S g Ti w414016 w829054 hTi w408410
  filter_upwards [w829054, w408410, w414016.1.eventually_ge_atTop 3] with m hR hO h3 x hx i
  obtain ⟨⟨hb, w557112, w512847⟩, -⟩ := hR x hx
  have w857782 : (1 : ℝ) ≤ T m := by linarith
  obtain ⟨w795422, hnm, w588651, w350140, heq, -⟩ := w512847.2 i
  obtain ⟨w048289, hnm', w863614, -, heq', w882862⟩ := w512847.2 (D.a i)
  have w375114 : ∀ j r s, |toR (g m x) j r s| ≤ T m := by
    intro j r s
    rw [w888075]
    exact hb j r s
  have ci : ∀ j r s, toR (g m x) j r s = 0 ∨ 1 ≤ (toR (g m x) j r s) ^ 2 :=
    fun j r s => w380890 _
  rw [Matrix.det_fin_two] at w350140
  constructor
  · intro hj
    have hj0 := hTi hj
    have w619423 : 3 * T m ^ 2 < (x.1 (D.a i)).im := (hO x hx (D.a i) hj0).mpr hj
    have hc0 : toR (g m x) i 1 0 = 0 :=
      w675091 w857782 (w375114 i 0 0) (w375114 i 0 1) (w375114 i 1 0) (w375114 i 1 1) (ci i 1 0) w795422 hnm w588651 w619423 heq
    have w697155 : g m x i 1 0 = 0 := by
      rw [w888075] at hc0
      exact_mod_cast hc0
    refine ⟨w697155, ?_⟩
    have hd := w557112 i
    rw [Matrix.det_fin_two, w697155, mul_zero, sub_zero] at hd
    exact hd
  · intro hj
    have hle : (x.1 (D.a i)).im ≤ 3 * T m ^ 2 := by
      by_cases hj0 : D.a i ∈ w744651 D
      · exact not_lt.mp (fun h => hj ((hO x hx (D.a i) hj0).mp h))
      · have w906346 : D.a i ∈ D.w145145 := by
          by_contra hn
          exact hj0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, D.w824370 i, hn⟩)
        obtain ⟨w824370, hc⟩ := w882862 w906346
        rw [w824370] at heq'
        have hc1 : 1 ≤ (toR (g m x) (D.a i) 1 0) ^ 2 := (ci _ 1 0).resolve_left hc
        exact w616348 w857782 (w375114 _ 0 0) (w375114 _ 0 1) (w375114 _ 1 0) (w375114 _ 1 1) hc1 w863614 heq'
    exact w308946 h3 (w375114 i 0 0) (w375114 i 0 1) (w375114 i 1 0) (w375114 i 1 1) (ci i 1 0) (ci i 1 1)
      w350140 w795422 w588651 (w661520 w048289 hnm' w863614) hle heq

def w696289 (N : ℕ) : Finset ℤ :=
  N.divisors.image (fun d : ℕ => (d : ℤ)) ∪ N.divisors.image (fun d : ℕ => -(d : ℤ))

theorem w270401 (N : ℕ) : (w696289 N).card ≤ 2 * N.divisors.card := by
  unfold w696289
  calc _ ≤ (N.divisors.image (fun d : ℕ => (d : ℤ))).card +
        (N.divisors.image (fun d : ℕ => -(d : ℤ))).card := Finset.card_union_le _ _
    _ ≤ N.divisors.card + N.divisors.card := add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * N.divisors.card := by ring

theorem w731646 {N : ℕ} (hN : N ≠ 0) {a b : ℤ} (h : a * b = (N : ℤ)) : a ∈ w696289 N := by
  have hd : a.natAbs ∈ N.divisors := by
    rw [Nat.mem_divisors]
    refine ⟨?_, hN⟩
    have h1 : a ∣ (N : ℤ) := ⟨b, h.symm⟩
    have h2 := Int.natAbs_dvd_natAbs.mpr h1
    simpa using h2
  unfold w696289
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  rcases Int.natAbs_eq a with e | e
  · exact Or.inl ⟨a.natAbs, hd, e.symm⟩
  · exact Or.inr ⟨a.natAbs, hd, e.symm⟩

def v499387 (N : ℕ) : Finset (ℤ × ℤ) := (w696289 N).image (fun a => (a, (N : ℤ) / a))

theorem w476916 (N : ℕ) : (v499387 N).card ≤ 2 * N.divisors.card :=
  Finset.card_image_le.trans (w270401 N)

theorem w160298 {N : ℕ} (hN : N ≠ 0) {a b : ℤ} (h : a * b = (N : ℤ)) : (a, b) ∈ v499387 N := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [zero_mul] at h
    exact hN (by exact_mod_cast h.symm)
  refine Finset.mem_image.mpr ⟨a, w731646 hN h, ?_⟩
  rw [Int.eq_ediv_of_mul_eq_right ha h]

theorem w158559 {n : ℕ} (w193074 η ε C' : ℝ) (hT : 2 ≤ w193074) (w277446 : ε * n ≤ η / 8) (hε : 0 ≤ ε)
    (hC' : 1 ≤ C') (w376869 : (2 * C') ^ n ≤ w193074 ^ (η / 8)) (w403459 : Fin n → ℕ)
    (w729679 : ∀ i, (w403459 i : ℝ) ≤ 2 * w193074 ^ 2)
    (hτ : ∀ i, ((w403459 i).divisors.card : ℝ) ≤ C' * (w403459 i : ℝ) ^ ε) (I : Finset (Fin n)) :
    ((Fintype.piFinset (fun i => if i ∈ I then v499387 (w403459 i) else {((0 : ℤ), (0 : ℤ))})).card : ℝ)
      ≤ w193074 ^ (η / 2) := by
  rw [Fintype.card_piFinset, Nat.cast_prod]
  have w404670 : (0 : ℝ) ≤ w193074 := by linarith
  have w706548 : 1 ≤ w193074 ^ (3 * ε) := Real.one_le_rpow (by linarith) (by linarith)
  have hfac : ∀ i, (((if i ∈ I then v499387 (w403459 i) else {((0 : ℤ), (0 : ℤ))}).card : ℕ) : ℝ)
      ≤ 2 * C' * w193074 ^ (3 * ε) := by
    intro i
    split_ifs with hi
    · have h1 : (w403459 i : ℝ) ≤ w193074 ^ 3 := by
        nlinarith [w729679 i, sq_nonneg w193074, mul_nonneg (sq_nonneg w193074) (sub_nonneg.2 hT)]
      have h2 : (w403459 i : ℝ) ^ ε ≤ (w193074 ^ 3) ^ ε := Real.rpow_le_rpow (Nat.cast_nonneg _) h1 hε
      have h3 : (w193074 ^ 3 : ℝ) ^ ε = w193074 ^ (3 * ε) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul w404670]
        norm_num
      have h4 : C' * (w403459 i : ℝ) ^ ε ≤ C' * w193074 ^ (3 * ε) :=
        mul_le_mul_of_nonneg_left (h2.trans_eq h3) (by linarith)
      have h5 : ((v499387 (w403459 i)).card : ℝ) ≤ 2 * ((w403459 i).divisors.card : ℝ) := by
        exact_mod_cast w476916 (w403459 i)
      linarith [hτ i]
    · rw [Finset.card_singleton, Nat.cast_one]
      nlinarith
  calc ∏ i, (((if i ∈ I then v499387 (w403459 i) else {((0 : ℤ), (0 : ℤ))}).card : ℕ) : ℝ)
      ≤ ∏ _i : Fin n, (2 * C' * w193074 ^ (3 * ε)) :=
        Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => hfac i)
    _ = (2 * C' * w193074 ^ (3 * ε)) ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = (2 * C') ^ n * w193074 ^ (3 * ε * n) := by rw [mul_pow, ← Real.rpow_mul_natCast w404670]
    _ ≤ w193074 ^ (η / 8) * w193074 ^ (3 * η / 8) := by
        apply mul_le_mul w376869 (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
          (Real.rpow_nonneg w404670 _) (Real.rpow_nonneg w404670 _)
    _ = w193074 ^ (η / 2) := by
        rw [← Real.rpow_add (by linarith)]
        congr 1
        ring

open Classical in
theorem w562703 : w211692.GL.w691539 := by
  intro w900200 hPc w026351 D T N S g I w414016 w829054 w886819 hI
  obtain ⟨η, hη, hcard⟩ := w886819
  have hε : 0 < η / (8 * ((D.n : ℝ) + 1)) := by positivity
  obtain ⟨C, hC⟩ := w026351 _ hε
  have w277446 : η / (8 * ((D.n : ℝ) + 1)) * D.n ≤ η / 8 := by
    have e : η / (8 * ((D.n : ℝ) + 1)) * ((D.n : ℝ) + 1) = η / 8 := by
      rw [← div_div, div_mul_cancel₀ _ (by positivity : ((D.n : ℝ) + 1) ≠ 0)]
    have h1 : η / (8 * ((D.n : ℝ) + 1)) * D.n ≤ η / (8 * ((D.n : ℝ) + 1)) * ((D.n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hε.le
    linarith
  have w821773 : (1 : ℝ) ≤ max C 1 := le_max_right _ _
  let φ : ℕ → X D.n 0 → Fin D.n → ℤ × ℤ :=
    fun m x i => if i ∈ I then (g m x i 0 0, g m x i 1 1) else (0, 0)
  let w511153 : ℕ → Finset (Finset (X D.n 0)) :=
    fun m => ((S m).image (φ m)).image (fun v => (S m).filter (fun x => φ m x = v))
  have hcov : ∀ᶠ m in w947202, ((w511153 m).card : ℝ) ≤ T m ^ (η / 2) ∧
      ∀ x ∈ S m, ∃ B ∈ w511153 m, x ∈ B := by
    have w944431 := w414016.1.eventually_ge_atTop 2
    have w022006 := ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < η / 8)).comp w414016.1).eventually_ge_atTop
      ((2 * max C 1) ^ D.n)
    filter_upwards [w829054, hI, w944431, w022006] with m hR hIm h2 w863501
    refine ⟨?_, fun x hx => ⟨(S m).filter (fun y => φ m y = φ m x),
      Finset.mem_image.mpr ⟨φ m x, Finset.mem_image_of_mem _ hx, rfl⟩,
      Finset.mem_filter.mpr ⟨hx, rfl⟩⟩⟩
    by_cases w713276 : (S m).Nonempty
    · obtain ⟨x0, hx0⟩ := w713276
      obtain ⟨⟨w055743, w090100, w019127⟩, -⟩ := hR x0 hx0
      have w128625 : ∀ i, N m i ≠ 0 := by
        intro i h0
        have hp := (w019127.2 i).2.2.2.1
        rw [w883004, w090100 i, h0] at hp
        simp at hp
      have w729679 : ∀ i, (N m i : ℝ) ≤ 2 * T m ^ 2 := by
        intro i
        have e : (N m i : ℝ) = (g m x0 i 0 0 : ℝ) * (g m x0 i 1 1 : ℝ) -
            (g m x0 i 0 1 : ℝ) * (g m x0 i 1 0 : ℝ) := by
          have hd := w090100 i
          rw [Matrix.det_fin_two] at hd
          exact_mod_cast hd.symm
        rw [e]
        exact v743440 (w055743 i 0 0) (w055743 i 0 1) (w055743 i 1 0) (w055743 i 1 1)
      have hτ : ∀ i, ((N m i).divisors.card : ℝ) ≤ max C 1 * (N m i : ℝ) ^ (η / (8 * ((D.n : ℝ) + 1))) := by
        intro i
        have h1 := hC (N m i) (Nat.one_le_iff_ne_zero.mpr (w128625 i))
        have h3 : C * (N m i : ℝ) ^ (η / (8 * ((D.n : ℝ) + 1))) ≤
            max C 1 * (N m i : ℝ) ^ (η / (8 * ((D.n : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        linarith
      have hsub : (S m).image (φ m) ⊆
          Fintype.piFinset (fun i => if i ∈ I then v499387 (N m i) else {((0 : ℤ), (0 : ℤ))}) := by
        intro v w573381
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp w573381
        rw [Fintype.mem_piFinset]
        intro i
        by_cases hi : i ∈ I
        · simp only [φ, if_pos hi]
          exact w160298 (w128625 i) (hIm x hx i hi).2
        · simp only [φ, if_neg hi]
          exact Finset.mem_singleton_self _
      have w810971 := w158559 (T m) η _ (max C 1) h2 w277446 hε.le w821773 w863501 (N m) w729679 hτ I
      have hc1 : (w511153 m).card ≤ ((S m).image (φ m)).card := Finset.card_image_le
      have w009678 := Finset.card_le_card hsub
      have hc3 : ((w511153 m).card : ℝ) ≤
          ((Fintype.piFinset (fun i => if i ∈ I then v499387 (N m i) else {((0 : ℤ), (0 : ℤ))})).card : ℝ) := by
        exact_mod_cast hc1.trans w009678
      exact hc3.trans w810971
    · have hS0 : S m = ∅ := Finset.not_nonempty_iff_eq_empty.mp w713276
      have w144612 : w511153 m = ∅ := by simp [w511153, hS0]
      rw [w144612, Finset.card_empty, Nat.cast_zero]
      exact Real.rpow_nonneg (by linarith) _
  obtain ⟨S', hsub, w619423, w000881⟩ := hPc (X D.n 0) T w414016.1 S η hη hcard w511153 hcov
  let w340883 : ℕ → Fin D.n → ℤ × ℤ := fun m =>
    if h : ∃ v, S' m ⊆ (S m).filter (fun x => φ m x = v) then h.choose else fun _ => (0, 0)
  refine ⟨S', fun m i => (w340883 m i).1, fun m i => (w340883 m i).2, hsub, w619423, ?_⟩
  filter_upwards [w000881] with m hm x hx i hi
  obtain ⟨B, hB, hSB⟩ := hm
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hB
  have hex : ∃ v, S' m ⊆ (S m).filter (fun x => φ m x = v) := ⟨v, hSB⟩
  have w920957 : w340883 m = hex.choose := by
    simp only [w340883]
    rw [dif_pos hex]
  have hx' := (Finset.mem_filter.mp (hex.choose_spec hx)).2
  rw [← w920957] at hx'
  have hxi := congrFun hx' i
  simp only [φ, if_pos hi] at hxi
  show g m x i 0 0 = (w340883 m i).1 ∧ g m x i 1 1 = (w340883 m i).2
  rw [← hxi]
  exact ⟨rfl, rfl⟩

end

end w211692.GL.w945594
