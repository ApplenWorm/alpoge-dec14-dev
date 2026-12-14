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
  rw [Fin.sum_univ_eq_sum_range (fun i => C (f.coeff i) * X ^ i)]
  ext n
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · rfl
  · exact (coeff_eq_zero_of_degree_lt (hf.trans_le (by exact_mod_cast not_lt.1 h))).symm

theorem w437831 {q f : A[X]} {m e : ℕ} (hq : q.natDegree ≤ m) (hf : f.degree < e) :
    (q * f).degree < (e + m : ℕ) := by
  refine (degree_mul_le q f).trans_lt ?_
  rw [Nat.cast_add, add_comm (e : WithBot ℕ)]
  exact (add_le_add_left (degree_le_of_natDegree_le hq) _).trans_lt (WithBot.add_lt_add_left (by simp) hf)

theorem w600344 {e : ℕ} (i : Fin e) : (X ^ (i : ℕ) : A[X]).degree < e :=
  (degree_X_pow_le _).trans_lt (by exact_mod_cast i.2)

theorem w414260 (q : A[X]) {f : A[X]} {e : ℕ} (hf : f.degree < e) (e' : ℕ) :
    w165934 q e e' *ᵥ v325187 e f = v325187 e' (q * f) := by
  funext r
  conv_rhs => rw [← w991481 hf]
  simp only [mulVec, dotProduct, w165934, v325187, Finset.mul_sum, finsetSum_coeff, mul_left_comm q, coeff_C_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem w429412 (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) : (w881701 g i).natDegree ≤ 1 := natDegree_linear_le

theorem w628479 (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) (n : ℕ) : (w881701 g i ^ n).natDegree ≤ n := by
  simpa using natDegree_pow_le_of_le n (w429412 g i)

theorem w087731 (g : Matrix (Fin 2) (Fin 2) A) {e : ℕ} (j : Fin e) :
    (w881701 g 0 ^ (j : ℕ) * w881701 g 1 ^ (e - 1 - j)).degree < e := by
  refine degree_le_natDegree.trans_lt (Nat.cast_lt.2 (natDegree_mul_le.trans_lt ?_))
  have h₀ := w628479 g 0 j
  have h₁ := w628479 g 1 (e - 1 - j)
  omega

theorem w824963 {e : ℕ} (x : Fin e → A) : ∃ f : A[X], f.degree < e ∧ x = v325187 e f := by
  refine ⟨∑ i, C (x i) * X ^ (i : ℕ), ?_, funext fun i => ?_⟩
  · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe e)).2 fun i _ => ?_)
    exact (degree_C_mul_X_pow_le _ _).trans_lt (Nat.cast_lt.2 i.2)
  · simp [v325187, Fin.val_inj]

theorem w139590 {e : ℕ} {f f' : A[X]} (hf : f.degree < e) (hf' : f'.degree < e)
    (h : v325187 e f = v325187 e f') : f = f' := by
  rw [← w991481 hf, ← w991481 hf']
  exact Finset.sum_congr rfl fun i _ => congrArg (C · * _) (congrFun h i)

def val (p : A × A) (d : ℕ) (f : A[X]) : A := MvPolynomial.eval ![p.1, p.2] (f.homogenize d)

theorem w772498 (p : A × A) (d : ℕ) (f : A[X]) :
    val p d f = ∑ i : Fin (d + 1), p.1 ^ (i : ℕ) * p.2 ^ (d - i) * f.coeff i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => p.1 ^ i * p.2 ^ (d - i) * f.coeff i), val, homogenize, map_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [MvPolynomial.eval_monomial, Finsupp.prod_fintype, mul_comm]

theorem v939105 (p : A × A) {f f' : A[X]} {d d' : ℕ} (h : f.natDegree ≤ d) (h' : f'.natDegree ≤ d') :
    val p (d + d') (f * f') = val p d f * val p d' f' := by
  rw [val, homogenize_mul _ _ h h', map_mul, val, val]

theorem w812884 (p : A × A) (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) :
    val p 1 (w881701 g i) = g i 0 * p.1 + g i 1 * p.2 := by
  simp [w772498, w881701, coeff_X, coeff_C]
  ring

theorem w994723 (p : A × A) (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) (n : ℕ) :
    val p n (w881701 g i ^ n) = (g i 0 * p.1 + g i 1 * p.2) ^ n := by
  induction n with
  | zero => simp [w772498]
  | succ n ih => rw [pow_succ, v939105 p (w628479 g i n) (w429412 g i), ih, w812884, pow_succ]

theorem w720371 {B : Type} [CommRing B] (φ : A →+* B) (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) :
    (w881701 g i).map φ = w881701 (g.map φ) i := by
  simp [w881701]

theorem w902598 {B : Type} [CommRing B] (φ : A →+* B) (g : Matrix (Fin 2) (Fin 2) A) (e : ℕ) :
    (w741098 g e).map φ = w741098 (g.map φ) e := by
  ext i j
  simp only [Matrix.map_apply, w741098, ← w720371, ← Polynomial.map_pow, ← Polynomial.map_mul, coeff_map]

theorem w911748 (γ : Matrix (Fin 2) (Fin 2) A) (p : A × A) (e : ℕ) : w781849 p e * w741098 γ e =
    w781849 (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) e := by
  ext u j
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by have := j.2; omega⟩
  have h := v939105 p (w628479 γ 0 j) (w628479 γ 1 (d - j))
  rw [w994723, w994723, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 j.2), w772498] at h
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
  have h := congrFun₂ (w911748 (g.map C) (w881701 γ 0, w881701 γ 1) e) () j
  simp only [← w902598, w781849, Matrix.mul_apply, Matrix.map_apply, ← w261051] at h
  rw [w741098, ← h, finsetSum_coeff, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun m _ => coeff_mul_C _ _ _

theorem w593872 (e : ℕ) : w741098 (1 : Matrix (Fin 2) (Fin 2) A) e = 1 := by
  ext i j
  simp [w741098, w881701, coeff_X_pow, Matrix.one_apply, Fin.ext_iff]

theorem w879700 {K : Type} [Field K] {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (e : ℕ) :
    (w741098 g e).det ≠ 0 := by
  have h := congrArg det (w582074 g g⁻¹ e)
  rw [Matrix.mul_nonsing_inv g hg.isUnit, w593872, det_one, det_mul] at h
  exact right_ne_zero_of_mul (h ▸ one_ne_zero)

end w357961.w904492.w175413
