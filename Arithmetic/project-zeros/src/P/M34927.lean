module

public import P.M29847

@[expose] public section

noncomputable section

namespace w920300.w403676

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466

namespace w325147

def w101594 (t : ℚ) (i : ℕ) : PowerSeries ℚ :=
  PowerSeries.C (t⁻¹ ^ i) * PowerSeries.rescale (-t⁻¹) (PowerSeries.mk 1 ^ i)

theorem w348202 {t : ℚ} (ht : t ≠ 0) (i : ℕ) :
    (PowerSeries.C t + PowerSeries.X) ^ i * w101594 t i = 1 := by
  have h1 : PowerSeries.C t + PowerSeries.X =
      PowerSeries.C t * PowerSeries.rescale (-t⁻¹) (1 - PowerSeries.X) := by
    rw [map_sub, map_one, PowerSeries.rescale_X, mul_sub, mul_one, ← mul_assoc, ← map_mul,
      mul_neg, mul_inv_cancel₀ ht, map_neg, map_one]
    ring
  rw [h1, w101594, _root_.mul_pow, ← map_pow, ← map_pow]
  calc _ = PowerSeries.C (t ^ i * t⁻¹ ^ i) *
        PowerSeries.rescale (-t⁻¹) ((1 - PowerSeries.X) ^ i * PowerSeries.mk 1 ^ i) := by
        rw [map_mul, map_mul]; ring
    _ = 1 := by
        rw [← _root_.mul_pow, ← _root_.mul_pow, mul_inv_cancel₀ ht, mul_comm (1 - PowerSeries.X),
          PowerSeries.mk_one_mul_one_sub_eq_one]
        simp

theorem w117406 (t : ℚ) {i : ℕ} (hi : 1 ≤ i) (o : ℕ) :
    PowerSeries.coeff o (w101594 t i) =
      (-1) ^ o * ((i + o - 1).choose o : ℚ) * t ^ (-((i + o : ℕ) : ℤ)) := by
  obtain ⟨d, rfl⟩ : ∃ d, i = d + 1 := ⟨i - 1, by omega⟩
  rw [w101594, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
    PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_mk,
    show d + 1 + o - 1 = d + o by omega, Nat.choose_symm_add, _root_.zpow_neg, _root_.zpow_natCast, ← _root_.inv_pow,
    pow_add, _root_.neg_pow]
  ring

def w686271 {e : ℕ} (f : Fin e → ℚ) : ℚ[X] := ∑ i : Fin e, C (f i) * Polynomial.X ^ (i : ℕ)

theorem w842144 {e : ℕ} (he : 1 ≤ e) (f : Fin e → ℚ) : (w686271 f).natDegree < e := by
  by_cases h : w686271 f = 0
  · rw [h, natDegree_zero]; omega
  · exact (natDegree_lt_iff_degree_lt h).2 (degree_sum_fin_lt f)

theorem w968007 (q : ℚ[X]) {e e' : ℕ} (f : Fin e → ℚ) (r : Fin e') :
    (w165934 q e e').mulVec f r = (q * w686271 f).coeff r := by
  simp only [Matrix.mulVec, dotProduct, w165934, w686271, Finset.mul_sum, finset_sum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, coeff_C_mul, mul_comm]

theorem w764392 {x y : ℚ} (hy : y ≠ 0) {e : ℕ} (f : Fin e → ℚ) :
    (w781849 (x, y) e).mulVec f () = y ^ (e - 1) * (w686271 f).eval (x / y) := by
  simp only [Matrix.mulVec, dotProduct, w781849, w686271, eval_finset_sum, eval_mul, eval_C,
    eval_pow, eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : y ^ (e - 1) = y ^ (e - 1 - i) * y ^ (i : ℕ) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hi, div_pow]
  field_simp

section Node

variable {A : v746865} {k : ℕ} (F : w831772 A k)

def w222183 (v : Fin k) : ℚ[X] := ∏ w ∈ Finset.univ.erase v, (Polynomial.X - C (F.node w : ℚ))

def w075613 : ℚ[X] := ∏ w, (Polynomial.X - C (F.node w : ℚ))

theorem w046646 (v : Fin k) : w075613 F = (Polynomial.X - C (F.node v : ℚ)) * w222183 F v :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ v)).symm

def v489398 (a : ℕ) (w321856 : Fin (2 * F.w669257) × Fin k → ℚ) : ℚ[X] :=
  ∑ w957165 : Fin (2 * F.w669257) × Fin k, C ((a : ℚ) ^ (-((2 * F.w669257 - w957165.1 : ℕ) : ℤ)) * w321856 w957165) *
    ((Polynomial.X - C (F.node w957165.2 : ℚ)) ^ (w957165.1 : ℕ) * w222183 F w957165.2 ^ (2 * F.w669257))

theorem w790514 (a : ℕ) (w321856 : Fin (2 * F.w669257) × Fin k → ℚ) (r : Fin (k * (2 * F.w669257))) :
    (w837720 ℚ F.v139598 * F.v593690 a).mulVec w321856 r = (v489398 F a w321856).coeff r := by
  have w428092 : ∀ w957165 : Fin (2 * F.w669257) × Fin k,
      (((Polynomial.X - C (F.node w957165.2)) ^ (w957165.1 : ℕ) * F.w313477 w957165.2 ^ (2 * F.w669257) : ℤ[X]).map (Int.castRingHom ℚ)) =
        (Polynomial.X - C (F.node w957165.2 : ℚ)) ^ (w957165.1 : ℕ) * w222183 F w957165.2 ^ (2 * F.w669257) := by
    intro w957165
    simp [w831772.w313477, w222183, Polynomial.map_prod]
  rw [← Matrix.mulVec_mulVec]
  have hd : (F.v593690 a).mulVec w321856 = fun w957165 => (a : ℚ) ^ (-((2 * F.w669257 - w957165.1 : ℕ) : ℤ)) * w321856 w957165 := by
    funext w957165
    simp [w831772.v593690, Matrix.mulVec_diagonal]
  rw [hd]
  simp only [Matrix.mulVec, dotProduct, v489398, finset_sum_coeff, coeff_C_mul]
  refine Finset.sum_congr rfl fun w957165 _ => ?_
  rw [← w428092 w957165, coeff_map]
  simp only [w837720, Matrix.map_apply, w831772.v139598, Matrix.of_apply, eq_intCast]
  ring

theorem w237644 (a : ℕ) (w321856 : Fin (2 * F.w669257) × Fin k → ℚ) :
    (v489398 F a w321856).natDegree < k * (2 * F.w669257) := by
  have hpi : ∀ v, (w222183 F v).natDegree ≤ k - 1 := by
    intro v
    refine (natDegree_prod_le _ _).trans ?_
    rw [Finset.sum_congr rfl fun w _ => natDegree_X_sub_C (F.node w : ℚ), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
  have hR := F.w992836
  have hk := F.two_le
  have hle : (v489398 F a w321856).natDegree ≤ (2 * F.w669257 - 1) + 2 * F.w669257 * (k - 1) := by
    refine natDegree_sum_le_of_forall_le _ _ fun w957165 _ => ?_
    refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (add_le_add ?_ ?_))
    · refine natDegree_pow_le.trans ?_
      rw [natDegree_X_sub_C, mul_one]
      omega
    · exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hpi w957165.2))
  have h2 : k * (2 * F.w669257) = 2 * F.w669257 * (k - 1) + 2 * F.w669257 := by
    obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  rw [h2]
  generalize 2 * F.w669257 * (k - 1) = M at hle ⊢
  omega

def w122235 (a : ℕ) (w : Fin k) : ℚ := F.node w + (a : ℚ)⁻¹

theorem w337824 {a : ℕ} (ha : (a : ℚ) ≠ 0) (c : Fin k) (m : ℕ) :
    F.w900565 a c m = C (a : ℚ) * (Polynomial.X - C (w122235 F a (F.v111767 c m))) := by
  rw [w831772.w900565, w122235, mul_sub, ← C_mul, mul_add, mul_inv_cancel₀ ha]

theorem w425150 {a : ℕ} (ha : (a : ℚ) ≠ 0) (c : Fin k) (m : ℕ) (w : Fin k) :
    (F.w900565 a c m).eval (w122235 F a w) = a * ((F.node w : ℚ) - F.node (F.v111767 c m)) := by
  rw [w831772.w900565, w122235]
  simp only [eval_sub, eval_mul, eval_C, eval_X]
  rw [mul_add, mul_inv_cancel₀ ha]
  ring

theorem w877973 {a : ℕ} (ha : (a : ℚ) ≠ 0) (c : Fin k) (n : ℕ) :
    (∏ m ∈ Finset.range n, F.w900565 a c m).natDegree = n := by
  rw [natDegree_prod _ _ (fun m _ => ?_)]
  · have h1 : ∀ m ∈ Finset.range n, (F.w900565 a c m).natDegree = 1 := fun m _ => by
      rw [w337824 F ha, natDegree_C_mul ha, natDegree_X_sub_C]
    rw [Finset.sum_congr rfl h1]
    simp
  · rw [w337824 F ha]
    exact mul_ne_zero (C_ne_zero.2 ha) (X_sub_C_ne_zero _)

theorem w322997 {a : ℕ} (ha : (a : ℚ) ≠ 0) (c : Fin k) (n : ℕ) :
    (∏ m ∈ Finset.range n, F.w900565 a c m) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun m _ => by
    rw [w337824 F ha]
    exact mul_ne_zero (C_ne_zero.2 ha) (X_sub_C_ne_zero _)

theorem w627733 {a : ℕ} (ha : (a : ℚ) ≠ 0) (w v : Fin k) :
    w122235 F a w - F.node v = (F.u a w v : ℚ) / a := by
  simp only [w122235, w831772.u]
  push_cast
  field_simp
  ring

theorem w746434 {a : ℕ} (ha : (a : ℚ) ≠ 0) (w : Fin k) :
    (w075613 F).eval (w122235 F a w) = ∏ v, (F.u a w v : ℚ) / a := by
  rw [w075613, eval_prod]
  exact Finset.prod_congr rfl fun v _ => by rw [eval_sub, eval_X, eval_C, w627733 F ha]

theorem w932665 {a : ℕ} (ha : (a : ℚ) ≠ 0) {w : Fin k} (hu : ∀ v, F.u a w v ≠ 0) :
    (w075613 F).eval (w122235 F a w) ≠ 0 := by
  rw [w746434 F ha]
  exact Finset.prod_ne_zero_iff.2 fun v _ => div_ne_zero (Int.cast_ne_zero.2 (hu v)) ha

def shift (s : ℚ) : ℚ[X] →+* PowerSeries ℚ :=
  Polynomial.coeToPowerSeries.ringHom.comp (taylorAlgHom s).toRingHom

theorem w921992 (s : ℚ) (p : ℚ[X]) : shift s p = ((taylor s p : ℚ[X]) : PowerSeries ℚ) := rfl

theorem w851390 (s r : ℚ) : shift s (C r) = PowerSeries.C r := by
  rw [w921992, taylor_C, Polynomial.coe_C]

theorem w519043 (s r : ℚ) :
    shift s (Polynomial.X - C r) = PowerSeries.C (s - r) + PowerSeries.X := by
  rw [map_sub, w851390, w921992, taylor_X, Polynomial.coe_add, Polynomial.coe_X,
    Polynomial.coe_C, map_sub]
  ring

theorem w965808 (s : ℚ) (p : ℚ[X]) :
    PowerSeries.constantCoeff (shift s p) = p.eval s := by
  rw [w921992, Polynomial.constantCoeff_coe, taylor_coeff_zero]

def w577833 (a : ℕ) (w : Fin k) (o : ℕ) (w321856 : Fin (2 * F.w669257) × Fin k → ℚ) : ℚ :=
  ∑ w957165 : Fin (2 * F.w669257) × Fin k, (-1 : ℚ) ^ o * ((2 * F.w669257 - w957165.1 + o - 1).choose o : ℚ) *
    (F.u a w w957165.2 : ℚ) ^ (-((2 * F.w669257 - w957165.1 + o : ℕ) : ℤ)) * w321856 w957165

theorem w384784 (a : ℕ) (c : Fin k) (w321856 : Fin (2 * F.w669257) × Fin k → ℚ)
    (n : Fin (k * (2 * F.w669257))) : (F.v388986 a c).mulVec w321856 n = w577833 F a (F.v111767 c n) (n / k) w321856 := by
  simp only [Matrix.mulVec, dotProduct, w831772.v388986, Matrix.of_apply, w577833]

def w930249 (a : ℕ) (w : Fin k) (w321856 : Fin (2 * F.w669257) × Fin k → ℚ) : PowerSeries ℚ :=
  ∑ w957165 : Fin (2 * F.w669257) × Fin k, PowerSeries.C ((a : ℚ) ^ (-((2 * F.w669257 - w957165.1 : ℕ) : ℤ)) * w321856 w957165) *
    w101594 ((F.u a w w957165.2 : ℚ) / a) (2 * F.w669257 - w957165.1)

theorem w371351 {a : ℕ} (ha : (a : ℚ) ≠ 0) (w : Fin k) (w321856 : Fin (2 * F.w669257) × Fin k → ℚ)
    (o : ℕ) : PowerSeries.coeff o (w930249 F a w w321856) = (a : ℚ) ^ o * w577833 F a w o w321856 := by
  rw [w930249, map_sum, w577833, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w957165 _ => ?_
  have hi : 1 ≤ 2 * F.w669257 - w957165.1 := by omega
  have w462571 : (a : ℚ) ^ (-((2 * F.w669257 - w957165.1 : ℕ) : ℤ)) * (a : ℚ) ^ (((2 * F.w669257 - w957165.1 + o : ℕ) : ℤ)) =
      (a : ℚ) ^ o := by
    rw [← _root_.zpow_add₀ ha, ← _root_.zpow_natCast]
    congr 1
    push_cast
    ring
  rw [PowerSeries.coeff_C_mul, w117406 _ hi, div_eq_mul_inv, _root_.mul_zpow, _root_.inv_zpow', neg_neg, ← w462571]
  ring

theorem w980789 (c T P I : PowerSeries ℚ) {j i R : ℕ} (hR : R = j + i) (h : T ^ i * I = 1) :
    c * (T ^ j * P ^ R) = (T * P) ^ R * (c * I) := by
  subst hR
  linear_combination (-(c * (T ^ j * P ^ (j + i)))) * h

theorem w717995 {a : ℕ} (ha : (a : ℚ) ≠ 0) {w : Fin k} (hu : ∀ v, F.u a w v ≠ 0)
    (w321856 : Fin (2 * F.w669257) × Fin k → ℚ) :
    shift (w122235 F a w) (v489398 F a w321856) = shift (w122235 F a w) (w075613 F ^ (2 * F.w669257)) * w930249 F a w w321856 := by
  rw [v489398, map_sum, w930249, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w957165 _ => ?_
  have ht : (F.u a w w957165.2 : ℚ) / a ≠ 0 := div_ne_zero (Int.cast_ne_zero.2 (hu w957165.2)) ha
  have key := w348202 ht (2 * F.w669257 - w957165.1)
  rw [w046646 F w957165.2]
  simp only [map_mul, map_pow, w519043, w851390, w627733 F ha]
  exact w980789 _ _ _ _ (by omega) key

end Node

end w325147

end w920300.w403676
