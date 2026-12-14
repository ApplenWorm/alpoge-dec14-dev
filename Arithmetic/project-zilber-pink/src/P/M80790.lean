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
  induction b using OnePoint.rec <;> simp only [w543399, w503266, reflect_zero, zero_comp]

theorem w540491 (b : OnePoint k) (D : ℕ) (p q : k[X]) : v807956 b D (p - q) = v807956 b D p - v807956 b D q := by
  induction b using OnePoint.rec <;> simp only [w543399, w503266, reflect_sub, sub_comp]

theorem w714488 (b : OnePoint k) (D : ℕ) (a : k) (q : k[X]) : v807956 b D (C a * q) = C a * v807956 b D q := by
  induction b using OnePoint.rec <;>
    simp only [w543399, w503266, reflect_C_mul, mul_comp, C_comp]

theorem w308255 (b : OnePoint k) {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) :
    v807956 b (D + E) (p * q) = v807956 b D p * v807956 b E q := by
  induction b using OnePoint.rec <;> simp only [w543399, w503266, reflect_mul p q hp hq, mul_comp]

theorem w726736 (b : OnePoint k) : v807956 b 0 (1 : k[X]) = 1 := by
  induction b using OnePoint.rec <;> simp only [w543399, w503266, reflect_one, pow_zero, one_comp]

theorem w672001 (b : OnePoint k) {p : k[X]} (hp : p.natDegree ≤ 1) (m : ℕ) :
    v807956 b m (p ^ m) = v807956 b 1 p ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, w726736]
  | succ m ih =>
    rw [pow_succ, pow_succ, w308255 b (natDegree_pow_le_of_le m hp |>.trans (by rw [mul_one])) hp, ih]

theorem w848436 (b : OnePoint k) : (v957874 b).Monic := by
  induction b using OnePoint.rec <;> [exact monic_one; exact monic_X_sub_C _]

theorem w456052 (b : OnePoint k) : (v957874 b).natDegree ≤ 1 := by
  induction b using OnePoint.rec <;>
    simp only [w176482, w924634, natDegree_one, natDegree_X_sub_C, zero_le_one, le_refl]

theorem w055544 (b : OnePoint k) (m : ℕ) : (v957874 b ^ m).natDegree ≤ m := by
  simpa using natDegree_pow_le_of_le m (w456052 b)

theorem w109435 (b : OnePoint k) : v807956 b 1 (v957874 b) = X := by
  induction b using OnePoint.rec <;>
    simp only [w176482, w924634, w543399, w503266, reflect_one, pow_one, sub_comp, X_comp, C_comp,
      add_sub_cancel_right]

theorem w288393 (b : OnePoint k) (e : ℕ) : (w310061 b e).natDegree ≤ e := by
  induction b using OnePoint.rec <;>
    [exact natDegree_X_pow_le e; exact (natDegree_one (R := k)).trans_le (Nat.zero_le e)]

theorem w299665 (b : OnePoint k) (e : ℕ) : v807956 b e (w310061 b e) = 1 := by
  induction b using OnePoint.rec with
  | infty =>
    show reflect e (X ^ e) = 1
    rw [reflect_monomial, revAt_le le_rfl, Nat.sub_self, pow_zero]
  | coe c => exact one_comp

theorem w009496 {b b' : OnePoint k} (h : b ≠ b') : IsCoprime X (v807956 b' 1 (v957874 b)) := by
  induction b using OnePoint.rec with
  | infty =>
    induction b' using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe c' => rw [w176482, w503266, one_comp]; exact isCoprime_one_right
  | coe c =>
    induction b' using OnePoint.rec with
    | infty =>
      have hX : reflect 1 (X : k[X]) = 1 := by
        rw [← pow_one (X : k[X]), reflect_monomial, revAt_le le_rfl, Nat.sub_self, pow_zero]
      rw [w924634, w543399, reflect_sub, reflect_C, hX]
      exact ⟨C c, 1, by ring⟩
    | coe c' =>
      have hd : c' - c ≠ 0 := sub_ne_zero.2 fun e => h (by rw [e])
      rw [w924634, w503266, sub_comp, X_comp, C_comp]
      refine ⟨-C (c' - c)⁻¹, C (c' - c)⁻¹, ?_⟩
      have e : -C (c' - c)⁻¹ * X + C (c' - c)⁻¹ * (X + C c' - C c) = C ((c' - c)⁻¹ * (c' - c)) := by
        simp only [C_mul, C_sub]; ring
      rw [e, inv_mul_cancel₀ hd, C_1]

theorem w606123 (b : OnePoint k) (D : ℕ) (q : k[X]) : w929671 b D 0 q := by
  rw [w929671, pow_zero]; exact one_dvd _

theorem w921236 (b : OnePoint k) (D m : ℕ) : w929671 b D m (0 : k[X]) := by
  rw [w929671, w462667]; exact dvd_zero _

theorem w929671.mono {b : OnePoint k} {D m m' : ℕ} {q : k[X]} (h : w929671 b D m q) (hm : m' ≤ m) :
    w929671 b D m' q :=
  (pow_dvd_pow X hm).trans h

theorem w929671.v121055 {b : OnePoint k} {D m : ℕ} {p q : k[X]} (hp : w929671 b D m p) (hq : w929671 b D m q) :
    w929671 b D m (p - q) := by
  rw [w929671, w540491]; exact dvd_sub hp hq

theorem w929671.v338785 {b : OnePoint k} {D m : ℕ} {q : k[X]} (a : k) (hq : w929671 b D m q) : w929671 b D m (C a * q) := by
  rw [w929671, w714488]; exact hq.mul_left _

theorem w929671.mul {b : OnePoint k} {D E m m' : ℕ} {p q : k[X]} (dp : p.natDegree ≤ D) (dq : q.natDegree ≤ E)
    (hp : w929671 b D m p) (hq : w929671 b E m' q) : w929671 b (D + E) (m + m') (p * q) := by
  rw [w929671, w308255 b dp dq, pow_add]; exact mul_dvd_mul hp hq

theorem w674039 (b : OnePoint k) (m : ℕ) : w929671 b m m (v957874 b ^ m) := by
  rw [w929671, w672001 b (w456052 b), w109435]

private theorem w850936 (D : ℕ) (q : k[X]) : w698702 OnePoint.infty D q = D - q.natDegree := rfl
private theorem w647049 (c : k) (D : ℕ) (q : k[X]) : w698702 (c : OnePoint k) D q = rootMultiplicity c q := rfl
private theorem w358663 {p q : k[X]} (r : k[X]) (h : p ∣ q) : p.comp r ∣ q.comp r := by
  obtain ⟨s, rfl⟩ := h; exact ⟨s.comp r, mul_comp p s r⟩

theorem w244066 {b : OnePoint k} {D m : ℕ} {q : k[X]} (h0 : q ≠ 0) (hq : q.natDegree ≤ D) :
    w929671 b D m q ↔ m ≤ w698702 b D q := by
  induction b using OnePoint.rec with
  | infty =>
    rw [w929671, w543399, w850936, X_pow_dvd_iff]
    constructor
    · intro H
      by_contra hlt
      have h1 := H (D - q.natDegree) (by omega)
      rw [coeff_reflect, revAt_le (by omega), Nat.sub_sub_self hq] at h1
      exact h0 (leadingCoeff_eq_zero.1 h1)
    · intro H d hd
      rw [coeff_reflect, revAt_le (by omega)]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  | coe c =>
    rw [w929671, w503266, w647049, le_rootMultiplicity_iff h0]
    constructor
    · intro H
      have h1 := w358663 (X - C c) H
      simpa [comp_assoc, X_pow_comp] using h1
    · intro H
      have h1 := w358663 (X + C c) H
      simpa [pow_comp] using h1

theorem w454966 {b : OnePoint k} {D m : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) :
    w929671 b D m q ↔ q = 0 ∨ m ≤ w698702 b D q := by
  by_cases h0 : q = 0
  · subst h0; simp only [true_or, iff_true]; exact w921236 b D m
  · simp only [h0, false_or]; exact w244066 h0 hq

theorem w241310 (b : OnePoint k) {D E : ℕ} {p q : k[X]} (dp : p.natDegree ≤ D) (dq : q.natDegree ≤ E)
    (hp : p ≠ 0) (hq : q ≠ 0) : w698702 b (D + E) (p * q) = w698702 b D p + w698702 b E q := by
  induction b using OnePoint.rec <;>
    simp only [w850936, w647049, natDegree_mul hp hq, rootMultiplicity_mul (mul_ne_zero hp hq)]
  omega

theorem w929671.v294428 {b : OnePoint k} {D m : ℕ} {p q : k[X]} (hp : w929671 b D m p) (hq : w929671 b D m q)
    (hp' : ¬ w929671 b D (m + 1) p) : ∃ a : k, w929671 b D (m + 1) (q - C a * p) := by
  obtain ⟨p', f670928⟩ := hp
  obtain ⟨q', eq⟩ := hq
  have h0 : p'.coeff 0 ≠ 0 := fun h => hp' (by rw [w929671, f670928, pow_succ]; exact mul_dvd_mul_left _ (X_dvd_iff.2 h))
  refine ⟨q'.coeff 0 / p'.coeff 0, ?_⟩
  have hx : X ∣ q' - C (q'.coeff 0 / p'.coeff 0) * p' := by
    rw [X_dvd_iff, coeff_sub, coeff_C_mul, div_mul_cancel₀ _ h0, sub_self]
  rw [w929671, w540491, w714488, f670928, eq, pow_succ,
    show X ^ m * q' - C (q'.coeff 0 / p'.coeff 0) * (X ^ m * p') =
      X ^ m * (q' - C (q'.coeff 0 / p'.coeff 0) * p') by ring]
  exact mul_dvd_mul_left _ hx

theorem w929671.v916542 {b : OnePoint k} {D m : ℕ} {q : k[X]} (h : w929671 b D m q) (h0 : q ≠ 0)
    (hq : q.natDegree ≤ D) : ∃ (e : ℕ) (r : k[X]), D = m + e ∧ r.natDegree ≤ e ∧ q = v957874 b ^ m * r := by
  have hm := (w244066 h0 hq).1 h
  induction b using OnePoint.rec with
  | infty =>
    rw [w850936] at hm
    exact ⟨D - m, q, by omega, by omega, by rw [w176482, one_pow, one_mul]⟩
  | coe c =>
    rw [w647049, le_rootMultiplicity_iff h0] at hm
    obtain ⟨r, rfl⟩ := hm
    have hr : r ≠ 0 := right_ne_zero_of_mul h0
    have hd := natDegree_mul (pow_ne_zero m (X_sub_C_ne_zero c)) hr
    rw [natDegree_pow, natDegree_X_sub_C, mul_one] at hd
    exact ⟨D - m, r, by omega, by omega, by rw [w924634]⟩

theorem w929671.w077936 {b b' : OnePoint k} (hb : b ≠ b') {m e m' : ℕ} {r : k[X]} (hr : r.natDegree ≤ e)
    (h : w929671 b' (m + e) m' (v957874 b ^ m * r)) : w929671 b' e m' r := by
  rw [w929671, w308255 b' (w055544 b m) hr, w672001 b' (w456052 b)] at h
  exact ((w009496 hb).pow).dvd_of_dvd_mul_left h

def w008604 (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) : k[X] := ∏ v ∈ N, v957874 (b v) ^ m v

theorem w993789 (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) : w008604 m N b ≠ 0 := by
  exact Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (w848436 (b v)).ne_zero

theorem w847601 (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    (w008604 m N b).natDegree ≤ ∑ v ∈ N, m v := by
  exact le_trans (natDegree_prod_le N _) (Finset.sum_le_sum fun v _ => w055544 (b v) (m v))

theorem w936437 (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    w008604 (fun v => 2 * n v) N b = w630136 n N b := by
  refine Finset.prod_congr rfl fun v _ => ?_
  induction b v using OnePoint.rec with
  | infty => exact one_pow _
  | coe c => rfl

theorem w931901 (m : ι → ℕ) {N : Finset ι} (b : ι → OnePoint k) {v : ι} (w573381 : v ∈ N) :
    w929671 (b v) (∑ w ∈ N, m w) (m v) (w008604 m N b) := by
  classical
  have h := w929671.mul (w055544 (b v) (m v)) (w847601 m (N.erase v) b) (w674039 (b v) (m v))
    (w606123 (b v) _ (w008604 m (N.erase v) b))
  rwa [add_zero, Finset.add_sum_erase N m w573381, w008604, Finset.mul_prod_erase N (fun w => v957874 (b w) ^ m w) w573381] at h

theorem w803581 (m : ι → ℕ) (b : ι → OnePoint k) (N : Finset ι) (hb : Set.InjOn b N) {D : ℕ}
    {q : k[X]} (h0 : q ≠ 0) (hq : q.natDegree ≤ D) (h : ∀ v ∈ N, w929671 (b v) D (m v) q) :
    ∃ (e : ℕ) (r : k[X]), D = ∑ v ∈ N, m v + e ∧ r.natDegree ≤ e ∧ q = w008604 m N b * r := by
  classical
  induction N using Finset.induction_on generalizing D q with
  | empty => exact ⟨D, q, by simp, hq, by simp [w008604]⟩
  | insert a s ha ih =>
    obtain ⟨e1, r1, hD, hr1, rfl⟩ := (h a (Finset.mem_insert_self a s)).v916542 h0 hq
    have hb' : Set.InjOn b s := hb.mono (by simp)
    have h1 : ∀ w ∈ s, w929671 (b w) e1 (m w) r1 := fun w hw => by
      have w713276 : b a ≠ b w := fun e => ha (by
        rw [hb (by simp) (by simp [hw]) e]; exact hw)
      have := h w (Finset.mem_insert_of_mem hw)
      rw [hD] at this
      exact w929671.w077936 w713276 hr1 this
    obtain ⟨e, r, he, hr, rfl⟩ := ih hb' (right_ne_zero_of_mul h0) hr1 h1
    refine ⟨e, r, by rw [Finset.sum_insert ha]; omega, hr, ?_⟩
    simp only [w008604, Finset.prod_insert ha, mul_assoc]

end w357961.w080701.w874080
