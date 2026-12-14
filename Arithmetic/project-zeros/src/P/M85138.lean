module
public import P.M75980

@[expose] public section

open Polynomial Matrix
open scoped BigOperators
noncomputable section
namespace w357961.w904492.w175413
variable {A : Type} [CommRing A]

def v325187 (e : ℕ) (f : A[X]) : Fin e → A := fun i => f.coeff i

theorem w991481 {f : A[X]} {e : ℕ} (hf : f.degree < e) :
    ∑ i : Fin e, C (f.coeff i) * X ^ (i : ℕ) = f := by
  ext n
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Fin.sum_univ_eq_sum_range (fun i => if n = i then f.coeff i else 0), Finset.sum_ite_eq]
  split_ifs with hn
  · rfl
  · exact (coeff_eq_zero_of_degree_lt
      (hf.trans_le (by exact_mod_cast not_lt.mp (Finset.mem_range.not.mp hn)))).symm

theorem w437831 {q f : A[X]} {m e : ℕ} (hq : q.natDegree ≤ m) (hf : f.degree < e) :
    (q * f).degree < (e + m : ℕ) := by
  by_cases h0 : f = 0
  · simp [h0]
  have hfe : f.natDegree < e := (natDegree_lt_iff_degree_lt h0).2 hf
  have h : (q * f).natDegree < e + m := natDegree_mul_le.trans_lt (by omega)
  exact degree_le_natDegree.trans_lt (by exact_mod_cast h)

theorem w600344 {e : ℕ} (i : Fin e) : (X ^ (i : ℕ) : A[X]).degree < e :=
  (degree_X_pow_le _).trans_lt (by exact_mod_cast i.isLt)

theorem w414260 (q : A[X]) {f : A[X]} {e : ℕ} (hf : f.degree < e) (e' : ℕ) :
    w165934 q e e' *ᵥ v325187 e f = v325187 e' (q * f) := by
  funext r
  conv_rhs => rw [← w991481 hf]
  simp only [mulVec, dotProduct, w165934, v325187, Finset.mul_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, coeff_C_mul, mul_comm]

theorem w429412 (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) : (w881701 g i).natDegree ≤ 1 :=
  natDegree_linear_le

theorem w628479 (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) (n : ℕ) : (w881701 g i ^ n).natDegree ≤ n := by
  simpa using natDegree_pow_le_of_le n (w429412 g i)

theorem w087731 (g : Matrix (Fin 2) (Fin 2) A) {e : ℕ} (j : Fin e) :
    (w881701 g 0 ^ (j : ℕ) * w881701 g 1 ^ (e - 1 - j)).degree < e := by
  have h0 := w628479 g 0 j
  have h1 := w628479 g 1 (e - 1 - j)
  have hj := j.isLt
  have h : (w881701 g 0 ^ (j : ℕ) * w881701 g 1 ^ (e - 1 - j)).natDegree < e :=
    natDegree_mul_le.trans_lt (by omega)
  exact degree_le_natDegree.trans_lt (by exact_mod_cast h)

theorem w824963 {e : ℕ} (x : Fin e → A) : ∃ f : A[X], f.degree < e ∧ x = v325187 e f := by
  refine ⟨∑ i : Fin e, C (x i) * X ^ (i : ℕ), degree_sum_fin_lt x, funext fun i => ?_⟩
  simp [v325187, Fin.val_inj]

theorem w139590 {e : ℕ} {f f' : A[X]} (hf : f.degree < e) (hf' : f'.degree < e)
    (h : v325187 e f = v325187 e f') : f = f' := by
  rw [← w991481 hf, ← w991481 hf']
  exact Finset.sum_congr rfl fun i _ => by rw [show f.coeff i = f'.coeff i from congrFun h i]

def val (p : A × A) (d : ℕ) (f : A[X]) : A := MvPolynomial.eval ![p.1, p.2] (f.homogenize d)

theorem w772498 (p : A × A) (d : ℕ) (f : A[X]) :
    val p d f = ∑ i : Fin (d + 1), p.1 ^ (i : ℕ) * p.2 ^ (d - i) * f.coeff i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => p.1 ^ i * p.2 ^ (d - i) * f.coeff i) (d + 1),
    ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.1 ^ i * p.2 ^ j * f.coeff i)]
  simp only [val, homogenize, map_sum, MvPolynomial.eval_monomial]
  refine Finset.sum_congr rfl fun kl _ => ?_
  simp [Finsupp.prod_pow, Fin.prod_univ_two]
  ring

theorem v939105 (p : A × A) {f f' : A[X]} {d d' : ℕ} (h : f.natDegree ≤ d) (h' : f'.natDegree ≤ d') :
    val p (d + d') (f * f') = val p d f * val p d' f' := by
  simp only [val, homogenize_mul _ _ h h', map_mul]

theorem w812884 (p : A × A) (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) :
    val p 1 (w881701 g i) = g i 0 * p.1 + g i 1 * p.2 := by
  simp [w772498, w881701, Fin.sum_univ_two, coeff_X, coeff_C]
  ring

theorem w994723 (p : A × A) (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) (n : ℕ) :
    val p n (w881701 g i ^ n) = (g i 0 * p.1 + g i 1 * p.2) ^ n := by
  induction n with
  | zero => simp [w772498]
  | succ n ih =>
    rw [pow_succ, v939105 p (w628479 g i n) (w429412 g i), ih, w812884, pow_succ]

theorem w720371 {B : Type} [CommRing B] (φ : A →+* B) (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) :
    (w881701 g i).map φ = w881701 (g.map φ) i := by
  simp [w881701]

theorem w902598 {B : Type} [CommRing B] (φ : A →+* B) (g : Matrix (Fin 2) (Fin 2) A) (e : ℕ) :
    (w741098 g e).map φ = w741098 (g.map φ) e := by
  ext i j
  simp only [Matrix.map_apply, w741098, ← w720371, ← Polynomial.map_pow, ← Polynomial.map_mul,
    Polynomial.coeff_map]

theorem w911748 (γ : Matrix (Fin 2) (Fin 2) A) (p : A × A) (e : ℕ) : w781849 p e * w741098 γ e =
    w781849 (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) e := by
  ext u j
  cases e with
  | zero => exact j.elim0
  | succ k =>
    have hj : (j : ℕ) + (k - j) = k := by omega
    have h := v939105 p (w628479 γ 0 j) (w628479 γ 1 (k - j))
    rw [hj, w994723, w994723, w772498] at h
    simp only [Matrix.mul_apply, w781849, w741098, add_tsub_cancel_right]
    exact h

theorem w335132 (g : Matrix (Fin 2) (Fin 2) A) {e : ℕ} (y : Fin e → A) :
    w741098 g e *ᵥ y = v325187 e (∑ j, C (y j) * (w881701 g 0 ^ (j : ℕ) * w881701 g 1 ^ (e - 1 - j))) := by
  funext i
  simp only [mulVec, dotProduct, w741098, v325187, finsetSum_coeff, coeff_C_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem w261051 (g γ : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) :
    w881701 (g * γ) i = C (g i 0) * w881701 γ 0 + C (g i 1) * w881701 γ 1 := by
  simp only [w881701, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]
  ring

theorem w582074 (g γ : Matrix (Fin 2) (Fin 2) A) (e : ℕ) : w741098 (g * γ) e = w741098 γ e * w741098 g e := by
  ext i j
  have h := congrFun (congrFun (w911748 (g.map C) (w881701 γ 0, w881701 γ 1) e) ()) j
  rw [← w902598] at h
  simp only [Matrix.mul_apply, w781849, Matrix.map_apply] at h
  change (w881701 (g * γ) 0 ^ (j : ℕ) * w881701 (g * γ) 1 ^ (e - 1 - j)).coeff i = _
  rw [w261051, w261051, ← h, finsetSum_coeff, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_mul_C]
  rfl

theorem w593872 (e : ℕ) : w741098 (1 : Matrix (Fin 2) (Fin 2) A) e = 1 := by
  ext i j
  simp [w741098, w881701, Matrix.one_apply, coeff_X_pow, Fin.ext_iff]

theorem w879700 {K : Type} [Field K] {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (e : ℕ) :
    (w741098 g e).det ≠ 0 := by
  have h : w741098 g e * w741098 g⁻¹ e = 1 := by
    rw [← w582074, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg), w593872]
  intro h0
  have h1 := congrArg Matrix.det h
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
  exact zero_ne_one h1

end w357961.w904492.w175413
