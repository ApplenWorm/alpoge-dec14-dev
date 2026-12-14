module

public import P.M64412

@[expose] public section

open Polynomial
noncomputable section
namespace w357961.w080701.w598954

variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]

def v489398 (D : ℕ) (q : k[X]) (x y : A) : A := MvPolynomial.aeval ![x, y] (q.homogenize D)

theorem w322277 (D : ℕ) (q : k[X]) (x y : A) :
    v489398 D q x y = ∑ i ∈ Finset.range (D + 1), algebraMap k A (q.coeff i) * x ^ i * y ^ (D - i) := by
  rw [v489398, homogenize, map_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two, mul_assoc]

theorem w964112 (D : ℕ) (p q : k[X]) (x y : A) : v489398 D (p + q) x y = v489398 D p x y + v489398 D q x y := by
  simp [v489398]

theorem w932369 (D : ℕ) (p q : k[X]) (x y : A) : v489398 D (p - q) x y = v489398 D p x y - v489398 D q x y := by
  simp [v489398]

theorem w324617 (D : ℕ) (c : k) (q : k[X]) (x y : A) :
    v489398 D (C c * q) x y = algebraMap k A c * v489398 D q x y := by
  simp [v489398]

theorem w514360 {ι : Type} (s : Finset ι) (D : ℕ) (q : ι → k[X]) (x y : A) :
    v489398 D (∑ i ∈ s, q i) x y = ∑ i ∈ s, v489398 D (q i) x y := by
  simp [v489398, homogenize_finsetSum]

theorem w800783 (D : ℕ) (x y : A) : v489398 D (1 : k[X]) x y = y ^ D := by
  simp [v489398]

theorem w097526 {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) (x y : A) :
    v489398 (D + E) (p * q) x y = v489398 D p x y * v489398 E q x y := by
  simp [v489398, homogenize_mul p q hp hq]

theorem w098780 {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) : (L ^ n).natDegree ≤ n := by
  simpa using natDegree_pow_le_of_le n hL

theorem w327504 {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) (x y : A) :
    v489398 n (L ^ n) x y = v489398 1 L x y ^ n := by
  induction n with
  | zero => simp [w800783]
  | succ n ih => rw [pow_succ, w097526 (w098780 hL n) hL, ih, pow_succ]

theorem w345397 (a b : k) (x y : A) :
    v489398 1 (C a * X + C b) x y = algebraMap k A a * x + algebraMap k A b * y := by
  simp [v489398]

theorem w921783 (D : ℕ) (q : k[X]) (c x y : A) : v489398 D q (c * x) (c * y) = c ^ D * v489398 D q x y := by
  rw [w322277, w322277, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  rw [Nat.add_sub_cancel_left]
  ring

theorem w531059 {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : v489398 D q X 1 = q :=
  aeval_homogenize_X_one q hq

theorem w830402 {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (v : k) : v489398 D q v 1 = q.eval v := by
  rw [v489398, aeval_homogenize_of_eq_one hq _ (by simp)]
  simp

theorem w223654 (D : ℕ) (q : k[X]) : v489398 D q (1 : k) 0 = q.coeff D := by
  rw [w322277, Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp
  · intro i hi
    have : D - i ≠ 0 := Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hi)
    simp [this]

theorem w012706 (D : ℕ) (q : k[X]) {L L' : k[X]} (hL : L.natDegree ≤ 1) (hL' : L'.natDegree ≤ 1) :
    (v489398 D q L L').natDegree ≤ D := by
  rw [w322277]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi' : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [mul_assoc, algebraMap_eq]
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
  have h₁ := w098780 hL i
  have h₂ := w098780 hL' (D - i)
  omega

theorem w525200 (D : ℕ) (q : k[X]) {L L' : k[X]} (hL : L.natDegree ≤ 1) (hL' : L'.natDegree ≤ 1) (x y : A) :
    v489398 D (v489398 D q L L') x y = v489398 D q (v489398 1 L x y) (v489398 1 L' x y) := by
  rw [w322277 D q L L', w514360, w322277 D q]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  rw [Nat.add_sub_cancel_left, mul_assoc, algebraMap_eq, w324617,
    w097526 (w098780 hL i) (w098780 hL' j), w327504 hL, w327504 hL',
    mul_assoc]

def w322294 (s : OnePoint k) : k := s.elim 1 id
def w978985 (s : OnePoint k) : k := s.elim 0 fun _ => 1
def val (D : ℕ) (q : k[X]) (s : OnePoint k) : k := v489398 D q (w322294 s) (w978985 s)
def v957874 (s : OnePoint k) : k[X] := s.elim 1 fun v => X - C v

theorem w498229 (f g : k[X]) : f.natDegree ≤ w555703 f g := le_max_left _ _

theorem w478139 (f g : k[X]) : g.natDegree ≤ w555703 f g := le_max_right _ _

theorem w402719 (D : ℕ) (q : k[X]) : val D q OnePoint.infty = q.coeff D := w223654 D q

theorem v013988 {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (v : k) : val D q v = q.eval v := w830402 hq v

theorem w949625 (s : OnePoint k) : (v957874 s).natDegree ≤ 1 := by
  cases s <;> simp [v957874]

theorem w197641 (s : OnePoint k) : v957874 s ≠ 0 := by
  cases s <;> simp [v957874, X_sub_C_ne_zero]

theorem w648389 (s : OnePoint k) : val 1 (v957874 s) s = 0 := by
  cases s with
  | infty => simp [w402719, v957874, coeff_one]
  | coe v => rw [v013988 (w949625 _)]; simp [v957874]

theorem w691135 {L : k[X]} (hL : L.natDegree ≤ 1) {s : OnePoint k} (h : val 1 L s = 0) :
    ∃ c : k, L = C c * v957874 s := by
  obtain ⟨a, b, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hL
  cases s with
  | infty => exact ⟨b, by simpa [val, w345397, w322294, w978985, v957874] using h⟩
  | coe v =>
    have hb : b = -(a * v) := by
      simp only [val, w345397, w322294, w978985, OnePoint.elim_some, id, Algebra.algebraMap_self_apply] at h
      linear_combination h
    exact ⟨a, by simp [hb, v957874, sub_eq_add_neg, mul_add]⟩

theorem w756280 {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) {s : OnePoint k} (h : val D q s ≠ 0) :
    IsCoprime (v957874 s) q := by
  cases s with
  | infty => exact isCoprime_one_left
  | coe v =>
    rw [v013988 hq] at h
    exact (irreducible_X_sub_C v).coprime_iff_not_dvd.mpr fun hd => h (dvd_iff_isRoot.mp hd)

theorem w845022 (l : OnePoint k) (f g : k[X]) : w465446 l f g = v489398 1 (v957874 l) g f := by
  cases l <;> simp [w465446, v957874, v489398]

theorem w354358 (f g : k[X]) (s : OnePoint k) :
    w689577 f g s = v455516 (val (w555703 f g) f s) (val (w555703 f g) g s) := by
  cases s with
  | infty => simp [w689577, w402719]
  | coe v => rw [v013988 (w498229 f g), v013988 (w478139 f g)]; rfl

theorem w866146 {b : OnePoint k} {D m : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    m ≤ w698702 b D q ↔ ∃ (E : ℕ) (r : k[X]), D = m + E ∧ r.natDegree ≤ E ∧ q = v957874 b ^ m * r := by
  cases b with
  | infty =>
    simp only [w698702, v957874, OnePoint.elim_infty, one_pow, one_mul]
    constructor
    · intro h
      exact ⟨D - m, q, by omega, by omega, rfl⟩
    · rintro ⟨E, r, rfl, hr, rfl⟩
      omega
  | coe v =>
    simp only [w698702, v957874, OnePoint.elim_some]
    rw [le_rootMultiplicity_iff h₀]
    constructor
    · rintro ⟨r, rfl⟩
      have hr : r ≠ 0 := right_ne_zero_of_mul h₀
      rw [natDegree_mul (left_ne_zero_of_mul h₀) hr, natDegree_pow, natDegree_X_sub_C, mul_one] at hq
      exact ⟨D - m, r, by omega, by omega, rfl⟩
    · rintro ⟨E, r, -, -, rfl⟩
      exact dvd_mul_right _ _

theorem w282397 (b : OnePoint k) (D : ℕ) {c : k} (hc : c ≠ 0) (q : k[X]) :
    w698702 b D (C c * q) = w698702 b D q := by
  cases b with
  | infty => simp [w698702, natDegree_C_mul hc]
  | coe v =>
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    · simp [w698702, rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc) hq)]

theorem w570510 {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    val (w555703 f g) f s ≠ 0 ∨ val (w555703 f g) g s ≠ 0 := by
  cases s with
  | infty =>
    rw [w402719, w402719]
    by_contra hc
    push Not at hc
    have key : ∀ {p : k[X]} {D : ℕ}, p.natDegree ≤ D → p.coeff D = 0 → p = 0 ∨ p.natDegree < D :=
      fun {p D} hp h0 => hp.eq_or_lt.imp_left fun e => leadingCoeff_eq_zero.mp (by rw [leadingCoeff, e, h0])
    have w713276 := h.ne_zero_or_ne_zero
    rcases key (le_max_left _ _) hc.1 with hf | hf <;> rcases key (le_max_right _ _) hc.2 with hg | hg <;>
      simp_all [w555703]
    omega
  | coe v =>
    rw [v013988 (w498229 f g), v013988 (w478139 f g)]
    exact aeval_ne_zero_of_isCoprime h v

theorem w892399 {D : ℕ} {f g : k[X]} (hf : f.natDegree ≤ D) (hg : g.natDegree ≤ D)
    (h : val D f OnePoint.infty ≠ 0 ∨ val D g OnePoint.infty ≠ 0) : w555703 f g = D := by
  rw [w402719, w402719] at h
  refine le_antisymm (max_le hf hg) ?_
  rcases h with h | h
  · exact le_max_of_le_left (le_natDegree_of_ne_zero h)
  · exact le_max_of_le_right (le_natDegree_of_ne_zero h)

theorem v335169 {c : k} (hc : c ≠ 0) (x y : k) : v455516 (c * x) (c * y) = v455516 x y := by
  by_cases hx : x = 0 <;> simp [v455516, hc, hx, mul_div_mul_left _ _ hc]

theorem w606654 {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ c : k, c ≠ 0 ∧ y = c * w322294 (v455516 x y) ∧ x = c * w978985 (v455516 x y) := by
  by_cases hx : x = 0
  · exact ⟨y, h.resolve_left (not_not.mpr hx), by simp [v455516, hx, w322294], by simp [v455516, hx, w978985]⟩
  · exact ⟨x, hx, by simp [v455516, hx, w322294, mul_div_cancel₀], by simp [v455516, hx, w978985]⟩

end w357961.w080701.w598954
