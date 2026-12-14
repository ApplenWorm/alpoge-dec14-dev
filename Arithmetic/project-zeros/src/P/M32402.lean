module

public import P.M57794
public import P.M21259
public import P.M00810

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace w920300.v493898.w704916.w855045

open w357961 w883580 w883580.Field w903466 w920300.v493898.w704916

namespace w757656

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {k : ℕ}

def w815489 (E : h.w555175 k) : L[X] := ∏ v, w904492.w881701 (E.g v) 0

def w627068 (E : h.w555175 k) (v : Fin k) : L[X] := ∏ w ∈ Finset.univ.erase v, w904492.w881701 (E.g w) 0

theorem w078425 (E : h.w555175 k) (v : Fin k) : w815489 E = w904492.w881701 (E.g v) 0 * w627068 E v :=
  (Finset.mul_prod_erase Finset.univ (fun w => w904492.w881701 (E.g w) 0) (Finset.mem_univ v)).symm

theorem w251573 (E : h.w555175 k) : (w815489 E).natDegree ≤ k := by
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ v, (w904492.w881701 (E.g v) 0).natDegree ≤ ∑ _v : Fin k, 1 :=
        Finset.sum_le_sum fun v _ => w904492.w175413.w429412 _ 0
    _ = k := by simp

theorem w568956 (E : h.w555175 k) (v : Fin k) (c : ℕ) : (w627068 E v ^ c).natDegree ≤ c * (k - 1) := by
  refine natDegree_pow_le.trans (Nat.mul_le_mul_left c ?_)
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ w ∈ Finset.univ.erase v, (w904492.w881701 (E.g w) 0).natDegree ≤ ∑ _w ∈ Finset.univ.erase v, 1 :=
        Finset.sum_le_sum fun w _ => w904492.w175413.w429412 _ 0
    _ = k - 1 := by simp [Finset.card_erase_of_mem]

theorem w751434 (E : h.w555175 k) (j m : ℕ) : (w815489 E ^ j * X ^ m).natDegree ≤ k * j + m :=
  natDegree_mul_le.trans (add_le_add ((natDegree_pow_le.trans (Nat.mul_le_mul_left j (w251573 E))).trans
    (le_of_eq (mul_comm j k))) (natDegree_X_pow_le m))

theorem w270020 (E : h.w555175 k) (h₀ : E.w932892 (0, 1)) : (w815489 E).coeff 0 ≠ 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, w815489, Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun v _ => ?_
  have := h₀.2 v
  simpa [w904492.w881701, w904492.v999155.v957874] using this

theorem w125866 (E : h.w555175 k) (v : Fin k) : (w282760 E v).map (algebraMap (𝓞 L) L) = w904492.w881701 (E.g v) 0 := by
  rw [w282760, w904492.w175413.w720371, E.cast v]

theorem w162545 (E : h.w555175 k) (b : ℕ) : (toF (w128421 E b) : Matrix (Fin (w779527 k b)) (Fin (w779527 k b)) L) =
    w904492.w042289.w270753 (fun m : Fin (w779527 k b) => w815489 E ^ ((w779527 k b - 1 - m) / k) * X ^ (m : ℕ)) (w779527 k b) := by
  ext r m
  simp only [toF, Matrix.map_apply, w128421, w904492.w042289.w270753]
  rw [← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow, Polynomial.map_X,
    w304344, Polynomial.map_prod]
  simp only [w125866]
  rfl

def sig (k b : ℕ) : Fin (k * b) ⊕ (Fin (w779527 k b) ⊕ Fin (k * b)) ≃ Fin (w779527 k (2 * b)) :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans (finSumFinEquiv.trans (finCongr (by unfold w779527; ring)))

theorem w256497 {b : ℕ} (m : Fin (k * b)) : (sig k b (Sum.inl m) : ℕ) = m := by simp [sig]

theorem w087591 {b : ℕ} (m : Fin (w779527 k b)) : (sig k b (Sum.inr (Sum.inl m)) : ℕ) = k * b + m := by simp [sig]

theorem w413065 {b : ℕ} (m : Fin (k * b)) : (sig k b (Sum.inr (Sum.inr m)) : ℕ) = k * b + (w779527 k b + m) := by
  simp [sig]

def w296623 (E : h.w555175 k) (b : ℕ) : Matrix (Fin (w779527 k (2 * b))) (Fin (k * b)) L :=
  (toF (w128421 E (2 * b))).submatrix id fun m => sig k b (Sum.inl m)

def w244853 (E : h.w555175 k) (b : ℕ) : Matrix (Fin (w779527 k (2 * b))) (Fin (w779527 k b)) L :=
  (toF (w128421 E (2 * b))).submatrix id fun m => sig k b (Sum.inr (Sum.inl m))

def w259276 (E : h.w555175 k) (b : ℕ) : Matrix (Fin (w779527 k (2 * b))) (Fin (k * b)) L :=
  (toF (w128421 E (2 * b))).submatrix id fun m => sig k b (Sum.inr (Sum.inr m))

theorem w400775 (E : h.w555175 k) (b : ℕ) (y : Fin (k * b) ⊕ (Fin (w779527 k b) ⊕ Fin (k * b)) → h.W.M.W) :
    v089970 h.W.M.W (toF (w128421 E (2 * b)) : Matrix (Fin (w779527 k (2 * b))) (Fin (w779527 k (2 * b))) L) (y ∘ (sig k b).symm) =
      v089970 h.W.M.W (w296623 E b) (fun m => y (Sum.inl m)) + (v089970 h.W.M.W (w244853 E b) (fun m => y (Sum.inr (Sum.inl m))) +
        v089970 h.W.M.W (w259276 E b) (fun m => y (Sum.inr (Sum.inr m)))) := by
  funext r
  simp only [Pi.add_apply, w830422, w296623, w244853, w259276, Matrix.submatrix_apply, id]
  rw [← Equiv.sum_comp (sig k b), Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

theorem w515045 (k b : ℕ) : w779527 k b = 2 * (k * b) := by unfold w779527; ring

theorem w536897 (k b : ℕ) : w779527 k (2 * b) = 4 * (k * b) := by unfold w779527; ring

theorem w632902 (E : h.w555175 k) (hk : 0 < k) (b : ℕ) :
    w296623 E b = w904492.w165934 (w815489 E ^ (3 * b)) (k * b) (w779527 k (2 * b)) *
      w904492.w042289.w270753 (fun m : Fin (k * b) => w815489 E ^ ((w779527 k (2 * b) - 1 - m) / k - 3 * b) * X ^ (m : ℕ))
        (k * b) := by
  have w795580 : ∀ m : Fin (k * b),
      (w815489 E ^ ((w779527 k (2 * b) - 1 - m) / k - 3 * b) * X ^ (m : ℕ)).natDegree < k * b := by
    intro m
    refine (w751434 E _ _).trans_lt ?_
    have h1 := Nat.mul_div_le (w779527 k (2 * b) - 1 - m) k
    have hm : (m : ℕ) < k * b := m.2
    rw [mul_tsub]
    rw [w536897] at h1 ⊢
    generalize (m : ℕ) = mv at h1 hm ⊢
    have w694113 : k * (3 * b) = 3 * (k * b) := by ring
    rw [w694113]
    generalize k * ((4 * (k * b) - 1 - mv) / k) = A at h1 ⊢
    generalize k * b = K at h1 hm ⊢
    omega
  rw [w904492.w042289.w884667 _ w795580]
  ext r m
  simp only [w296623, Matrix.submatrix_apply, id, w162545, w904492.w042289.w270753, w256497]
  congr 1
  have h3 : 3 * b ≤ (w779527 k (2 * b) - 1 - m) / k := by
    rw [Nat.le_div_iff_mul_le hk, w536897]
    have hm : (m : ℕ) < k * b := m.2
    have w694113 : 3 * b * k = 3 * (k * b) := by ring
    rw [w694113]
    generalize (m : ℕ) = mv at hm ⊢
    generalize k * b = K at hm ⊢
    omega
  rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' h3]

theorem w003634 (E : h.w555175 k) (hk : 0 < k) (b : ℕ) :
    w244853 E b = w904492.w165934 (w815489 E ^ b * X ^ (k * b)) (w779527 k b) (w779527 k (2 * b)) *
      (toF (w128421 E b) : Matrix (Fin (w779527 k b)) (Fin (w779527 k b)) L) := by
  have w795580 : ∀ m : Fin (w779527 k b), (w815489 E ^ ((w779527 k b - 1 - m) / k) * X ^ (m : ℕ)).natDegree < w779527 k b := by
    intro m
    refine (w751434 E _ _).trans_lt ?_
    have h1 := Nat.mul_div_le (w779527 k b - 1 - m) k
    have hm := m.2
    generalize k * ((w779527 k b - 1 - (m : ℕ)) / k) = A at h1 ⊢
    omega
  rw [w162545 E b, w904492.w042289.w884667 _ w795580]
  ext r m
  simp only [w244853, Matrix.submatrix_apply, id, w162545, w904492.w042289.w270753, w087591]
  congr 1
  have hj : (w779527 k (2 * b) - 1 - (k * b + (m : ℕ))) / k = b + (w779527 k b - 1 - m) / k := by
    have e1 : w779527 k (2 * b) - 1 - (k * b + (m : ℕ)) = (w779527 k b - 1 - m) + k * b := by
      have hm : (m : ℕ) < w779527 k b := m.2
      generalize (m : ℕ) = mv at hm ⊢
      rw [w515045] at hm
      rw [w536897, w515045]
      generalize k * b = K at hm ⊢
      omega
    rw [e1, Nat.add_mul_div_left _ _ hk, add_comm]
  rw [hj, pow_add, pow_add]
  ring

theorem w492278 (E : h.w555175 k) (hk : 0 < k) (b : ℕ) :
    w259276 E b = w904492.w165934 ((X : L[X]) ^ (3 * (k * b))) (k * b) (w779527 k (2 * b)) *
      w904492.w042289.w270753 (fun m : Fin (k * b) => w815489 E ^ ((k * b - 1 - m) / k) * X ^ (m : ℕ)) (k * b) := by
  have w795580 : ∀ m : Fin (k * b), (w815489 E ^ ((k * b - 1 - m) / k) * X ^ (m : ℕ)).natDegree < k * b := by
    intro m
    refine (w751434 E _ _).trans_lt ?_
    have h1 := Nat.mul_div_le (k * b - 1 - m) k
    have hm : (m : ℕ) < k * b := m.2
    generalize (m : ℕ) = mv at h1 hm ⊢
    generalize k * ((k * b - 1 - mv) / k) = A at h1 ⊢
    generalize k * b = K at h1 hm ⊢
    omega
  rw [w904492.w042289.w884667 _ w795580]
  ext r m
  simp only [w259276, Matrix.submatrix_apply, id, w162545, w904492.w042289.w270753, w413065]
  congr 1
  have hj : (w779527 k (2 * b) - 1 - (k * b + (w779527 k b + (m : ℕ)))) / k = (k * b - 1 - m) / k := by
    congr 1
    have hm : (m : ℕ) < k * b := m.2
    generalize (m : ℕ) = mv at hm ⊢
    rw [w536897, w515045]
    generalize k * b = K at hm ⊢
    omega
  have hx : k * b + (w779527 k b + (m : ℕ)) = 3 * (k * b) + m := by rw [w515045]; ring
  rw [hj, hx, pow_add]
  ring

theorem w771535 (E : h.w555175 k) (z : Fin k → h.W.M.F) (v : Fin k) (a : ℤ) (e : ℕ) :
    w206966 E z v a e = w904492.w327440.v272779 (E.g v) (fun j : ℕ => (z v).step ((a : ℝ) - (j : ℝ))) e :=
  rfl

theorem v210382 (z : Fin k → h.W.M.F) (v : Fin k) (c : ℝ) :
    Monotone fun j : ℕ => (z v).step (c - (j : ℝ)) := fun i j hij =>
  (z v).anti (by have : (i : ℝ) ≤ j := (by exact_mod_cast hij); linarith)

theorem w326867 : (X : L[X]) = w904492.w881701 (1 : Matrix (Fin 2) (Fin 2) L) 0 := by
  simp [w904492.w881701]

theorem w346194 (E : h.w555175 k) (h₀ : E.w932892 (0, 1)) (v : Fin k) :
    E.g v 0 0 * (1 : Matrix (Fin 2) (Fin 2) L) 0 1 - E.g v 0 1 * (1 : Matrix (Fin 2) (Fin 2) L) 0 0 ≠ 0 := by
  have := h₀.2 v
  simp only [w904492.v999155.v957874, mul_zero, mul_one, zero_add] at this
  simpa using this

theorem w454872 (E : h.w555175 k) (hk : 0 < k) (v : Fin k) (b : ℕ) :
    (w627068 E v ^ b * X ^ (k * b)).natDegree + w779527 k b ≤ w779527 k (2 * b) - b := by
  have h1 := w568956 E v b
  have h2 := natDegree_mul_le (p := w627068 E v ^ b) (q := (X : L[X]) ^ (k * b))
  have h3 := natDegree_X_pow_le (R := L) (k * b)
  have e1 : b * (k - 1) = k * b - b := by rw [mul_tsub, mul_one, mul_comm]
  have w594884 : b ≤ k * b := Nat.le_mul_of_pos_left b hk
  rw [e1] at h1
  rw [w536897, w515045]
  generalize (w627068 E v ^ b * X ^ (k * b)).natDegree = D at h2 ⊢
  generalize (w627068 E v ^ b).natDegree = D1 at h1 h2
  generalize ((X : L[X]) ^ (k * b)).natDegree = D2 at h2 h3
  generalize k * b = K at h1 h3 w594884 ⊢
  omega

theorem w365041 (E : h.w555175 k) (hk : 0 < k) (h₀ : E.w932892 (0, 1)) (u : Fin k → h.W.M.F) (b : ℕ) (v : Fin k) :
    v747052.Sub.v663963 (w904492.w165934 (w815489 E ^ b * X ^ (k * b)) (w779527 k b) (w779527 k (2 * b)))
      (w206966 E u v ((2 * b : ℕ) : ℤ) (w779527 k (2 * b))) = w206966 E u v (b : ℤ) (w779527 k b) := by
  have hS : ∀ w ∈ Finset.univ.erase v, E.g v 0 0 * E.g w 0 1 - E.g v 0 1 * E.g w 0 0 ≠ 0 :=
    fun w hw => sub_ne_zero.mpr (E.w560302 (Finset.ne_of_mem_erase hw).symm)
  have hsum : ∑ _w ∈ Finset.univ.erase v, b = k * b - b := by
    simp [Finset.card_erase_of_mem, Nat.sub_mul]
  have w594884 : b ≤ k * b := Nat.le_mul_of_pos_left b hk
  have w400209 : w779527 k (2 * b) = (w779527 k (2 * b) - b) + b := by
    rw [w536897]; generalize k * b = K at w594884 ⊢; omega
  have w238992 : w779527 k (2 * b) - b = (w779527 k b + k * b) + ∑ _w ∈ Finset.univ.erase v, b := by
    rw [hsum, w536897, w515045]; generalize k * b = K at w594884 ⊢; omega
  have w376242 : ((X : L[X]) ^ (k * b)).natDegree + w779527 k b ≤ w779527 k b + k * b := by
    rw [natDegree_X_pow, add_comm]
  have hF : w815489 E ^ b * X ^ (k * b) = w904492.w881701 (E.g v) 0 ^ b * (w627068 E v ^ b * X ^ (k * b)) := by
    rw [w078425 E v, mul_pow, mul_assoc]
  have hU : ∀ j : ℕ, (u v).step ((((2 * b : ℕ) : ℤ) : ℝ) - ((j + b : ℕ) : ℝ)) =
      (u v).step ((((b : ℕ) : ℤ) : ℝ) - (j : ℝ)) := fun j => by
    congr 1; push_cast; ring
  rw [w771535, w771535, hF, ← w904492.w042289.w250377 _ (w454872 E hk v b), ← v747052.Sub.v915491,
    w883580.w606270 (E.det v) b _ _ _ w400209]
  simp only [hU]
  rw [← w904492.w042289.w250377 (w627068 E v ^ b) w376242 (w779527 k (2 * b) - b), ← v747052.Sub.v915491]
  rw [show w627068 E v ^ b = ∏ w ∈ Finset.univ.erase v, w904492.w881701 (E.g w) 0 ^ b by rw [w627068, Finset.prod_pow]]
  rw [w883580.w182437 (E.det v) (v210382 u v _) E.g (fun _ => b) (Finset.univ.erase v) hS _ _ w238992]
  rw [w326867, w883580.w627534 (E.det v) (v210382 u v _) (w346194 E h₀ v) (k * b) (w779527 k b) _ rfl]

theorem w174840 (E : h.w555175 k) (hk : 0 < k) (b : ℕ) (v : Fin k) (U : ℕ → h.W.M.Sub Unit)
    (hU : ∀ j, U (j + b) = ⊤) :
    (⊤ : h.W.M.Sub (Fin (w779527 k b))).map (w904492.w165934 (w815489 E ^ b * X ^ (k * b)) (w779527 k b) (w779527 k (2 * b))) ≤
      w904492.w327440.v272779 (E.g v) U (w779527 k (2 * b)) := by
  have w594884 : b ≤ k * b := Nat.le_mul_of_pos_left b hk
  have w400209 : w779527 k (2 * b) = (w779527 k (2 * b) - b) + b := by
    rw [w536897]; generalize k * b = K at w594884 ⊢; omega
  rw [show w815489 E ^ b * X ^ (k * b) = w904492.w881701 (E.g v) 0 ^ b * (w627068 E v ^ b * X ^ (k * b)) by
    rw [w078425 E v, mul_pow, mul_assoc]]
  exact w925756 (E.det v) hU _ (w454872 E hk v b) w400209

theorem w147940 (E : h.w555175 k) (hk : 0 < k) (b : ℕ) (v : Fin k) (U : ℕ → h.W.M.Sub Unit)
    (hU : ∀ j, U (j + 3 * b) = ⊤) :
    (⊤ : h.W.M.Sub (Fin (k * b))).map (w904492.w165934 (w815489 E ^ (3 * b)) (k * b) (w779527 k (2 * b))) ≤
      w904492.w327440.v272779 (E.g v) U (w779527 k (2 * b)) := by
  have w594884 : b ≤ k * b := Nat.le_mul_of_pos_left b hk
  have hQ : (w627068 E v ^ (3 * b)).natDegree + k * b ≤ w779527 k (2 * b) - 3 * b := by
    have h1 := w568956 E v (3 * b)
    have e1 : 3 * b * (k - 1) = 3 * (k * b) - 3 * b := by rw [mul_tsub, mul_one]; ring_nf
    rw [e1] at h1
    rw [w536897]
    generalize (w627068 E v ^ (3 * b)).natDegree = D at h1 ⊢
    generalize k * b = K at h1 w594884 ⊢
    omega
  have hE : w779527 k (2 * b) = (w779527 k (2 * b) - 3 * b) + 3 * b := by
    rw [w536897]; generalize k * b = K at w594884 ⊢; omega
  rw [show w815489 E ^ (3 * b) = w904492.w881701 (E.g v) 0 ^ (3 * b) * w627068 E v ^ (3 * b) by rw [w078425 E v, mul_pow]]
  exact w925756 (E.det v) hU _ hQ hE

theorem w286274 (E : h.w555175 k) (h₀ : E.w932892 (0, 1)) (b : ℕ) (v : Fin k) {U : ℕ → h.W.M.Sub Unit}
    (hU : Monotone U) :
    v747052.Sub.v663963 (w904492.w165934 ((X : L[X]) ^ (3 * (k * b))) (k * b) (w779527 k (2 * b))) (w904492.w327440.v272779 (E.g v) U (w779527 k (2 * b))) =
      w904492.w327440.v272779 (E.g v) U (k * b) := by
  rw [w326867]
  exact w883580.w627534 (E.det v) hU (w346194 E h₀ v) _ _ _ (by rw [w536897]; ring)

end w757656

end w920300.v493898.w704916.w855045
