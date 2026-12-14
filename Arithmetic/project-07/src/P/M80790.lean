module

public import P.M64412

@[expose] public section

open Polynomial
noncomputable section
namespace w357961.w080701.w874080

variable {k : Type} [Field k] {ι : Type}

def v807956 (b : OnePoint k) (D : ℕ) (q : k[X]) : k[X] := b.elim (reflect D q) fun c => q.comp (X + C c)
def v957874 (b : OnePoint k) : k[X] := b.elim 1 fun c => X - C c
def w310061 (b : OnePoint k) (e : ℕ) : k[X] := b.elim (X ^ e) fun _ => 1
def w929671 (b : OnePoint k) (D m : ℕ) (q : k[X]) : Prop := X ^ m ∣ v807956 b D q

theorem w543399 (D : ℕ) (q : k[X]) : v807956 OnePoint.infty D q = reflect D q := rfl
theorem w503266 (c : k) (D : ℕ) (q : k[X]) : v807956 (c : OnePoint k) D q = q.comp (X + C c) := rfl
theorem w176482 : v957874 (OnePoint.infty : OnePoint k) = 1 := rfl
theorem w924634 (c : k) : v957874 (c : OnePoint k) = X - C c := rfl

theorem w462667 (b : OnePoint k) (D : ℕ) : v807956 b D (0 : k[X]) = 0 := by
  induction b using OnePoint.rec with
  | infty => simp [w543399]
  | coe c => simp [w503266]

theorem w540491 (b : OnePoint k) (D : ℕ) (p q : k[X]) : v807956 b D (p - q) = v807956 b D p - v807956 b D q := by
  induction b using OnePoint.rec with
  | infty => simp only [w543399, reflect_sub]
  | coe c => simp only [w503266, sub_comp]

theorem w714488 (b : OnePoint k) (D : ℕ) (a : k) (q : k[X]) : v807956 b D (C a * q) = C a * v807956 b D q := by
  induction b using OnePoint.rec with
  | infty => simp only [w543399, reflect_C_mul]
  | coe c => simp only [w503266, mul_comp, C_comp]

theorem w308255 (b : OnePoint k) {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) :
    v807956 b (D + E) (p * q) = v807956 b D p * v807956 b E q := by
  induction b using OnePoint.rec with
  | infty => exact reflect_mul p q hp hq
  | coe c => simp only [w503266, mul_comp]

theorem w726736 (b : OnePoint k) : v807956 b 0 (1 : k[X]) = 1 := by
  induction b using OnePoint.rec with
  | infty => simp [w543399]
  | coe c => simp [w503266]

theorem w672001 (b : OnePoint k) {p : k[X]} (hp : p.natDegree ≤ 1) (m : ℕ) :
    v807956 b m (p ^ m) = v807956 b 1 p ^ m := by
  induction m with
  | zero => simp [w726736]
  | succ m ih =>
    have hm : (p ^ m).natDegree ≤ m := natDegree_pow_le.trans (by nlinarith)
    rw [pow_succ, w308255 b hm hp, ih, pow_succ]

theorem w848436 (b : OnePoint k) : (v957874 b).Monic := by
  induction b using OnePoint.rec with
  | infty => exact monic_one
  | coe c => exact monic_X_sub_C c

theorem w456052 (b : OnePoint k) : (v957874 b).natDegree ≤ 1 := by
  induction b using OnePoint.rec with
  | infty => simp [w176482]
  | coe c => simp [w924634]

theorem w055544 (b : OnePoint k) (m : ℕ) : (v957874 b ^ m).natDegree ≤ m :=
  natDegree_pow_le.trans (by have := w456052 b; nlinarith)

theorem w109435 (b : OnePoint k) : v807956 b 1 (v957874 b) = X := by
  induction b using OnePoint.rec with
  | infty => simp [w543399, w176482]
  | coe c => simp [w503266, w924634]

theorem w288393 (b : OnePoint k) (e : ℕ) : (w310061 b e).natDegree ≤ e := by
  induction b using OnePoint.rec with
  | infty => simp [w310061]
  | coe c => simp [w310061]

theorem w299665 (b : OnePoint k) (e : ℕ) : v807956 b e (w310061 b e) = 1 := by
  induction b using OnePoint.rec with
  | infty => simp [w543399, w310061, reflect_monomial]
  | coe c => simp [w503266, w310061]

theorem w009496 {b b' : OnePoint k} (h : b ≠ b') : IsCoprime X (v807956 b' 1 (v957874 b)) := by
  rw [irreducible_X.coprime_iff_not_dvd, X_dvd_iff]
  induction b using OnePoint.rec with
  | infty =>
    induction b' using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe c' => simp [w503266, w176482]
  | coe c =>
    induction b' using OnePoint.rec with
    | infty => simp [w543399, w924634]
    | coe c' =>
      have hc : c' - c ≠ 0 := sub_ne_zero.2 fun e => h (by rw [e])
      simpa [w503266, w924634] using hc

theorem w606123 (b : OnePoint k) (D : ℕ) (q : k[X]) : w929671 b D 0 q := by simp [w929671]

theorem w921236 (b : OnePoint k) (D m : ℕ) : w929671 b D m (0 : k[X]) := by simp [w929671, w462667]

theorem w929671.mono {b : OnePoint k} {D m m' : ℕ} {q : k[X]} (h : w929671 b D m q) (hm : m' ≤ m) : w929671 b D m' q :=
  (pow_dvd_pow X hm).trans h

theorem w929671.v121055 {b : OnePoint k} {D m : ℕ} {p q : k[X]} (hp : w929671 b D m p) (hq : w929671 b D m q) :
    w929671 b D m (p - q) := by
  rw [w929671, w540491]
  exact dvd_sub hp hq

theorem w929671.v338785 {b : OnePoint k} {D m : ℕ} {q : k[X]} (a : k) (hq : w929671 b D m q) : w929671 b D m (C a * q) := by
  rw [w929671, w714488]
  exact Dvd.dvd.mul_left hq _

theorem w929671.mul {b : OnePoint k} {D E m m' : ℕ} {p q : k[X]} (dp : p.natDegree ≤ D) (dq : q.natDegree ≤ E)
    (hp : w929671 b D m p) (hq : w929671 b E m' q) : w929671 b (D + E) (m + m') (p * q) := by
  rw [w929671, w308255 b dp dq, pow_add]
  exact mul_dvd_mul hp hq

theorem w674039 (b : OnePoint k) (m : ℕ) : w929671 b m m (v957874 b ^ m) := by
  rw [w929671, w672001 b (w456052 b), w109435]

theorem w244066 {b : OnePoint k} {D m : ℕ} {q : k[X]} (h0 : q ≠ 0) (hq : q.natDegree ≤ D) :
    w929671 b D m q ↔ m ≤ w698702 b D q := by
  induction b using OnePoint.rec with
  | infty =>
    change X ^ m ∣ reflect D q ↔ m ≤ D - q.natDegree
    rw [X_pow_dvd_iff]
    constructor
    · intro h
      by_contra hm
      have hc := h (D - q.natDegree) (by omega)
      rw [coeff_reflect, revAt_le (by omega), Nat.sub_sub_self hq] at hc
      exact h0 (leadingCoeff_eq_zero.1 hc)
    · intro h j hj
      rw [coeff_reflect, revAt_le (by omega)]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  | coe c =>
    change X ^ m ∣ q.comp (X + C c) ↔ m ≤ rootMultiplicity c q
    rw [le_rootMultiplicity_iff h0, X_sub_C_pow_dvd_iff]

theorem w454966 {b : OnePoint k} {D m : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) :
    w929671 b D m q ↔ q = 0 ∨ m ≤ w698702 b D q := by
  by_cases h0 : q = 0
  · simp [h0, w921236]
  · simp [h0, w244066 h0 hq]

theorem w241310 (b : OnePoint k) {D E : ℕ} {p q : k[X]} (dp : p.natDegree ≤ D) (dq : q.natDegree ≤ E)
    (hp : p ≠ 0) (hq : q ≠ 0) : w698702 b (D + E) (p * q) = w698702 b D p + w698702 b E q := by
  induction b using OnePoint.rec with
  | infty =>
    change D + E - (p * q).natDegree = D - p.natDegree + (E - q.natDegree)
    rw [natDegree_mul hp hq]
    omega
  | coe c => exact rootMultiplicity_mul (mul_ne_zero hp hq)

theorem w929671.v294428 {b : OnePoint k} {D m : ℕ} {p q : k[X]} (hp : w929671 b D m p) (hq : w929671 b D m q)
    (hp' : ¬ w929671 b D (m + 1) p) : ∃ a : k, w929671 b D (m + 1) (q - C a * p) := by
  obtain ⟨p₁, f670928⟩ := hp
  obtain ⟨q₁, eq⟩ := hq
  have h1 : p₁.coeff 0 ≠ 0 := fun h => hp' (by
    rw [w929671, f670928, pow_succ]
    exact mul_dvd_mul_left _ (X_dvd_iff.2 h))
  refine ⟨q₁.coeff 0 / p₁.coeff 0, ?_⟩
  rw [w929671, w540491, w714488, f670928, eq, pow_succ, mul_left_comm, ← mul_sub]
  refine mul_dvd_mul_left _ (X_dvd_iff.2 ?_)
  rw [coeff_sub, coeff_C_mul, div_mul_cancel₀ _ h1, sub_self]

theorem w929671.v916542 {b : OnePoint k} {D m : ℕ} {q : k[X]} (h : w929671 b D m q) (h0 : q ≠ 0)
    (hq : q.natDegree ≤ D) : ∃ (e : ℕ) (r : k[X]), D = m + e ∧ r.natDegree ≤ e ∧ q = v957874 b ^ m * r := by
  rw [w244066 h0 hq] at h
  induction b using OnePoint.rec with
  | infty =>
    change m ≤ D - q.natDegree at h
    exact ⟨D - m, q, by omega, by omega, by simp [w176482]⟩
  | coe c =>
    obtain ⟨r, hr⟩ := (le_rootMultiplicity_iff h0).1 h
    have hr0 : r ≠ 0 := fun e => h0 (by rw [hr, e, mul_zero])
    have hd : q.natDegree = m + r.natDegree := by
      rw [hr, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero c)) hr0, natDegree_pow, natDegree_X_sub_C, mul_one]
    exact ⟨D - m, r, by omega, by omega, hr⟩

theorem w929671.w077936 {b b' : OnePoint k} (hb : b ≠ b') {m e m' : ℕ} {r : k[X]} (hr : r.natDegree ≤ e)
    (h : w929671 b' (m + e) m' (v957874 b ^ m * r)) : w929671 b' e m' r := by
  rw [w929671, w308255 b' (w055544 b m) hr, w672001 b' (w456052 b)] at h
  exact (w009496 hb).pow.dvd_of_dvd_mul_left h

def w008604 (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) : k[X] := ∏ v ∈ N, v957874 (b v) ^ m v

theorem w993789 (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) : w008604 m N b ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (w848436 (b v)).ne_zero

theorem w847601 (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    (w008604 m N b).natDegree ≤ ∑ v ∈ N, m v :=
  (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => w055544 (b v) (m v))

theorem w936437 (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    w008604 (fun v => 2 * n v) N b = w630136 n N b := by
  refine Finset.prod_congr rfl fun v _ => ?_
  induction b v using OnePoint.rec with
  | infty => simp [w176482]
  | coe c => simp [w924634]

theorem w931901 (m : ι → ℕ) {N : Finset ι} (b : ι → OnePoint k) {v : ι} (w573381 : v ∈ N) :
    w929671 (b v) (∑ w ∈ N, m w) (m v) (w008604 m N b) := by
  classical
  rw [w008604, ← Finset.mul_prod_erase N _ w573381, ← Finset.add_sum_erase N _ w573381]
  exact w929671.mul (m' := 0) (w055544 _ _) (w847601 m (N.erase v) b) (w674039 _ _)
    (w606123 _ _ _)

theorem w803581 (m : ι → ℕ) (b : ι → OnePoint k) (N : Finset ι) (hb : Set.InjOn b N) {D : ℕ}
    {q : k[X]} (h0 : q ≠ 0) (hq : q.natDegree ≤ D) (h : ∀ v ∈ N, w929671 (b v) D (m v) q) :
    ∃ (e : ℕ) (r : k[X]), D = ∑ v ∈ N, m v + e ∧ r.natDegree ≤ e ∧ q = w008604 m N b * r := by
  classical
  induction N using Finset.induction_on generalizing D q with
  | empty => exact ⟨D, q, by simp, hq, by simp [w008604]⟩
  | insert v N w573381 ih =>
    obtain ⟨e, r, rfl, hr, rfl⟩ := (h v (Finset.mem_insert_self v N)).v916542 h0 hq
    have w713276 : ∀ w ∈ N, b v ≠ b w := fun w hw e =>
      w573381 (hb (by simp) (by simp [hw]) e ▸ hw)
    obtain ⟨e', r', rfl, hr', rfl⟩ := ih (hb.mono (by simp)) (right_ne_zero_of_mul h0) hr
      fun w hw => (h w (Finset.mem_insert_of_mem hw)).w077936 (w713276 w hw) hr
    refine ⟨e', r', by rw [Finset.sum_insert w573381, add_assoc], hr', ?_⟩
    rw [w008604, w008604, Finset.prod_insert w573381, mul_assoc]

end w357961.w080701.w874080
