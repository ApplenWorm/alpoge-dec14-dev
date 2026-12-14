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
  simp only [v489398, homogenize, map_sum, MvPolynomial.aeval_monomial,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [Fin.prod_univ_two, mul_assoc]

theorem w964112 (D : ℕ) (p q : k[X]) (x y : A) : v489398 D (p + q) x y = v489398 D p x y + v489398 D q x y := by
  simp [v489398, homogenize_add]

theorem w932369 (D : ℕ) (p q : k[X]) (x y : A) : v489398 D (p - q) x y = v489398 D p x y - v489398 D q x y := by
  simp [v489398, homogenize_sub]

theorem w324617 (D : ℕ) (c : k) (q : k[X]) (x y : A) :
    v489398 D (C c * q) x y = algebraMap k A c * v489398 D q x y := by simp [v489398, homogenize_C_mul]

theorem w514360 {ι : Type} (s : Finset ι) (D : ℕ) (q : ι → k[X]) (x y : A) :
    v489398 D (∑ i ∈ s, q i) x y = ∑ i ∈ s, v489398 D (q i) x y := by simp [v489398, homogenize_finsetSum]

theorem w800783 (D : ℕ) (x y : A) : v489398 D (1 : k[X]) x y = y ^ D := by simp [v489398, homogenize_one]

theorem w097526 {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) (x y : A) :
    v489398 (D + E) (p * q) x y = v489398 D p x y * v489398 E q x y := by
  rw [v489398, homogenize_mul _ _ hp hq, map_mul]; rfl

theorem w098780 {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) : (L ^ n).natDegree ≤ n :=
  natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left n hL)

theorem w327504 {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) (x y : A) :
    v489398 n (L ^ n) x y = v489398 1 L x y ^ n := by
  induction n with
  | zero => simp [w800783]
  | succ n ih => rw [pow_succ, w097526 (w098780 hL n) hL, ih, pow_succ]

theorem w345397 (a b : k) (x y : A) :
    v489398 1 (C a * X + C b) x y = algebraMap k A a * x + algebraMap k A b * y := by
  simp [w322277, Finset.sum_range_succ, coeff_C, coeff_X]
  ring

theorem w921783 (D : ℕ) (q : k[X]) (c x y : A) : v489398 D q (c * x) (c * y) = c ^ D * v489398 D q x y := by
  rw [w322277, w322277, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mul_pow, mul_pow, ← pow_mul_pow_sub c (Finset.mem_range_succ_iff.mp hi)]
  ring

theorem w531059 {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : v489398 D q X 1 = q :=
  aeval_homogenize_X_one q hq

theorem w830402 {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (v : k) : v489398 D q v 1 = q.eval v := by
  rw [v489398, aeval_homogenize_of_eq_one hq _ (by simp)]; simp

theorem w223654 (D : ℕ) (q : k[X]) : v489398 D q (1 : k) 0 = q.coeff D := by
  rw [w322277, Finset.sum_eq_single D] <;> simp +contextual [Nat.sub_eq_zero_iff_le]
  exact fun _ _ _ => .inr (by omega)

theorem w012706 (D : ℕ) (q : k[X]) {L L' : k[X]} (hL : L.natDegree ≤ 1) (hL' : L'.natDegree ≤ 1) :
    (v489398 D q L L').natDegree ≤ D := by
  rw [w322277]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  rw [Polynomial.algebraMap_eq, mul_assoc]
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
  exact (add_le_add (w098780 hL i) (w098780 hL' _)).trans
    (Nat.add_sub_cancel' (Finset.mem_range_succ_iff.mp hi)).le

theorem w525200 (D : ℕ) (q : k[X]) {L L' : k[X]} (hL : L.natDegree ≤ 1) (hL' : L'.natDegree ≤ 1) (x y : A) :
    v489398 D (v489398 D q L L') x y = v489398 D q (v489398 1 L x y) (v489398 1 L' x y) := by
  rw [w322277 D q L L', w514360, w322277]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hm := w097526 (w098780 hL i) (w098780 hL' (D - i)) x y
  rw [Nat.add_sub_cancel' (Finset.mem_range_succ_iff.mp hi)] at hm
  rw [Polynomial.algebraMap_eq, mul_assoc, w324617, hm, w327504 hL, w327504 hL', mul_assoc]

def w322294 (s : OnePoint k) : k := s.elim 1 id
def w978985 (s : OnePoint k) : k := s.elim 0 fun _ => 1
def val (D : ℕ) (q : k[X]) (s : OnePoint k) : k := v489398 D q (w322294 s) (w978985 s)
def v957874 (s : OnePoint k) : k[X] := s.elim 1 fun v => X - C v

theorem w498229 (f g : k[X]) : f.natDegree ≤ w555703 f g := le_max_left _ _

theorem w478139 (f g : k[X]) : g.natDegree ≤ w555703 f g := le_max_right _ _

theorem w402719 (D : ℕ) (q : k[X]) : val D q OnePoint.infty = q.coeff D := w223654 D q

theorem v013988 {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (v : k) : val D q v = q.eval v := w830402 hq v

theorem w949625 (s : OnePoint k) : (v957874 s).natDegree ≤ 1 := by
  cases s with | infty => simp [v957874] | coe v => exact natDegree_X_sub_C_le (r := v)

theorem w197641 (s : OnePoint k) : v957874 s ≠ 0 := by
  cases s with | infty => exact one_ne_zero | coe v => exact X_sub_C_ne_zero v

theorem w648389 (s : OnePoint k) : val 1 (v957874 s) s = 0 := by
  cases s with
  | infty => rw [w402719]; simp [v957874, coeff_one]
  | coe v => rw [v013988 (w949625 _)]; simp [v957874]

theorem w691135 {L : k[X]} (hL : L.natDegree ≤ 1) {s : OnePoint k} (h : val 1 L s = 0) :
    ∃ c : k, L = C c * v957874 s := by
  obtain ⟨a, b, rfl⟩ : ∃ a b, L = C a * X + C b := ⟨_, _, eq_X_add_C_of_natDegree_le_one hL⟩
  cases s with
  | infty =>
    exact ⟨b, by simp_all [w402719, v957874]⟩
  | coe v =>
    rw [v013988 hL] at h; simp at h
    refine ⟨a, ?_⟩
    rw [show b = -(a * v) by linear_combination h]
    simp [v957874]
    ring

theorem w756280 {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) {s : OnePoint k} (h : val D q s ≠ 0) :
    IsCoprime (v957874 s) q := by
  cases s with
  | infty => exact isCoprime_one_left
  | coe v =>
    rw [v013988 hq] at h
    exact (irreducible_X_sub_C v).coprime_iff_not_dvd.mpr fun hd => h (dvd_iff_isRoot.mp hd)

theorem w845022 (l : OnePoint k) (f g : k[X]) : w465446 l f g = v489398 1 (v957874 l) g f := by
  cases l with
  | infty => show f = v489398 1 (1 : k[X]) g f; rw [w800783, pow_one]
  | coe v =>
    rw [show v957874 (v : OnePoint k) = C 1 * X + C (-v) by simp [v957874, sub_eq_add_neg], w345397]
    show g - C v * f = _; simp [Polynomial.algebraMap_eq]; ring

theorem w354358 (f g : k[X]) (s : OnePoint k) :
    w689577 f g s = v455516 (val (w555703 f g) f s) (val (w555703 f g) g s) := by
  cases s with
  | infty => rw [w402719, w402719]; rfl
  | coe v => rw [v013988 (w498229 f g), v013988 (w478139 f g)]; rfl

theorem w866146 {b : OnePoint k} {D m : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    m ≤ w698702 b D q ↔ ∃ (E : ℕ) (r : k[X]), D = m + E ∧ r.natDegree ≤ E ∧ q = v957874 b ^ m * r := by
  cases b with
  | infty =>
    show m ≤ D - q.natDegree ↔ ∃ E r, D = m + E ∧ r.natDegree ≤ E ∧ q = 1 ^ m * r
    simp only [one_pow, one_mul]
    exact ⟨fun h => ⟨D - m, q, by omega, by omega, rfl⟩, by rintro ⟨E, r, rfl, hr, rfl⟩; omega⟩
  | coe v =>
    show m ≤ rootMultiplicity v q ↔ ∃ E r, D = m + E ∧ r.natDegree ≤ E ∧ q = (X - C v) ^ m * r
    rw [le_rootMultiplicity_iff h₀]
    constructor
    · rintro ⟨r, rfl⟩
      have hr0 : r ≠ 0 := by rintro rfl; simp at h₀
      rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero v)) hr0, natDegree_pow, natDegree_X_sub_C] at hq
      exact ⟨D - m, r, by omega, by omega, rfl⟩
    · rintro ⟨E, r, -, -, hr⟩; exact ⟨r, hr⟩

theorem w282397 (b : OnePoint k) (D : ℕ) {c : k} (hc : c ≠ 0) (q : k[X]) :
    w698702 b D (C c * q) = w698702 b D q := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  cases b with
  | infty => show D - (C c * q).natDegree = D - q.natDegree; rw [natDegree_C_mul hc]
  | coe v =>
    show rootMultiplicity v (C c * q) = rootMultiplicity v q
    rw [rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc) hq), rootMultiplicity_C, zero_add]

private theorem w410254 {f g : k[X]} (h : IsCoprime f g)
    (e : max f.natDegree g.natDegree = f.natDegree) (hf : f.coeff (w555703 f g) = 0)
    (hg : g.coeff (w555703 f g) = 0) : False := by
  obtain rfl : f = 0 := leadingCoeff_eq_zero.mp (by rw [leadingCoeff, ← e]; exact hf)
  have hgd : g.natDegree = 0 := by simpa using e
  obtain rfl : g = 0 := by rw [eq_C_of_natDegree_eq_zero hgd]; simpa [w555703, hgd] using hg
  exact not_isUnit_zero (isCoprime_zero_left.mp h)

theorem w570510 {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    val (w555703 f g) f s ≠ 0 ∨ val (w555703 f g) g s ≠ 0 := by
  cases s with
  | infty =>
    rw [w402719, w402719]
    by_contra! hc
    rcases max_choice f.natDegree g.natDegree with e | e
    · exact w410254 h e hc.1 hc.2
    · have e' : w555703 g f = w555703 f g := max_comm _ _
      exact w410254 h.symm ((max_comm _ _).trans e) (e' ▸ hc.2) (e' ▸ hc.1)
  | coe v =>
    rw [v013988 (w498229 f g), v013988 (w478139 f g)]
    by_contra! hc
    exact not_isUnit_X_sub_C v (h.isUnit_of_dvd' (dvd_iff_isRoot.mpr hc.1) (dvd_iff_isRoot.mpr hc.2))

theorem w892399 {D : ℕ} {f g : k[X]} (hf : f.natDegree ≤ D) (hg : g.natDegree ≤ D)
    (h : val D f OnePoint.infty ≠ 0 ∨ val D g OnePoint.infty ≠ 0) : w555703 f g = D := by
  refine le_antisymm (max_le hf hg) ?_
  rcases h with h | h <;> rw [w402719] at h <;> simp [w555703, le_natDegree_of_ne_zero h]

private theorem w975440 (y : k) : v455516 0 y = OnePoint.infty := by simp [v455516]
private theorem w674976 {x : k} (hx : x ≠ 0) (y : k) : v455516 x y = ((y / x : k) : OnePoint k) := by
  simp [v455516, hx]

theorem v335169 {c : k} (hc : c ≠ 0) (x y : k) : v455516 (c * x) (c * y) = v455516 x y := by
  by_cases hx : x = 0 <;> simp [v455516, hx, hc, mul_div_mul_left]

theorem w606654 {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ c : k, c ≠ 0 ∧ y = c * w322294 (v455516 x y) ∧ x = c * w978985 (v455516 x y) := by
  by_cases hx : x = 0
  · subst hx
    rw [w975440]
    exact ⟨y, by simpa using h, (mul_one y).symm, (mul_zero y).symm⟩
  · rw [w674976 hx]; exact ⟨x, hx, (mul_div_cancel₀ y hx).symm, (mul_one x).symm⟩

end w357961.w080701.w598954
