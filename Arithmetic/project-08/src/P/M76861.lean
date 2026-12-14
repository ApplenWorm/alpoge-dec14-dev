module

public import P.M16208
public import P.M66127

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
namespace v746865
namespace w674267
variable {A : v746865} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

abbrev w016469 (n : ℕ) (t : Matrix κ ι ℤ) : Matrix (κ × Fin n) (ι × Fin n) ℤ := Matrix.blockDiagonal fun _ => t

omit [Fintype κ] in
theorem w753472 (n : ℕ) (t : Matrix κ ι ℤ) (x : ι × Fin n → A.M.W) (k : κ) (j : Fin n) :
    v089970 A.M.W (w837720 ℚ (w016469 n t)) x (k, j) = v089970 A.M.W (w837720 ℚ t) (fun i => x (i, j)) k := by
  simp [w830422, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, apply_ite (Int.cast (R := ℚ))]

theorem w930568 (n : ℕ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : w373349 (w016469 n t) (w427422 n S) = w427422 n (w373349 t S) :=
  w208474 fun x => by
    simp only [v501117, v089462]
    constructor
    · rintro ⟨y, hy, rfl⟩ j
      exact ⟨_, hy j, funext fun k => (w753472 n t y k j).symm⟩
    · intro h
      choose y hy hx using h
      refine ⟨fun p => y p.2 p.1, hy, funext fun ⟨k, j⟩ => ?_⟩
      rw [w753472]
      exact congrFun (hx j) k

omit [Fintype κ] in
theorem w988342 (n : ℕ) {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) :
    Function.Injective (w016469 n t).mulVec := by
  intro x y h
  ext ⟨i, j⟩
  refine congrFun (ht (a₁ := fun i => x (i, j)) (a₂ := fun i => y (i, j)) (funext fun k => ?_)) i
  simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply] using congrFun h (k, j)

omit [Fintype ι] [Fintype κ] in
theorem w309690 (n : ℕ) {t : Matrix κ ι ℤ} {r : ℝ} (ht : ∀ k i, t k i ≠ 0 → Real.log |(t k i : ℝ)| ≤ r) (p q)
    (h : w016469 n t p q ≠ 0) : Real.log |(w016469 n t p q : ℝ)| ≤ r := by
  simp only [Matrix.blockDiagonal_apply] at h ⊢
  split_ifs at h ⊢
  · exact ht _ _ h
  · exact absurd rfl h

theorem w553375 (n : ℕ) (t : Matrix κ ι ℤ) : w522081 (w016469 n t) = n * w522081 t := by
  classical
  have h (k : κ) (j : Fin n) : (Finset.univ.filter fun p => w016469 n t (k, j) p ≠ 0).card =
      (Finset.univ.filter fun i => t k i ≠ 0).card := by
    symm
    refine Finset.card_bij (fun i _ => (i, j)) ?_ ?_ ?_
    · simp [Matrix.blockDiagonal_apply]
    · simp
    · rintro ⟨i, j'⟩
      simp +contextual [Matrix.blockDiagonal_apply]
  unfold w522081
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_congr rfl fun j _ => by rw [Finset.filter_congr_decidable, h k j]]
  simp

theorem w514097 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') {t : Matrix κ ι ℤ}
    {t' : Matrix κ' ι' ℤ} (h : ∀ k i, t' (f k) (e i) = t k i) (S : A.M.Sub ι) :
    A.w752167 t' (v639631 e S) = A.w752167 t S := by
  have : t' = t.submatrix f.symm e.symm := by
    ext k i
    simp [← h]
  simp only [this, w752167, w018713]

theorem w405772 (t : Matrix κ ι ℤ) (t' : Matrix ν μ ℤ) (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    A.w752167 (Matrix.fromBlocks t 0 0 t') (w550236 S S') = A.w752167 t S + A.w752167 t' S' := by
  simp only [w752167, w370578, mul_add, ENNReal.tsum_add]

theorem w481486 (n : ℕ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.w752167 (w016469 n t) (w427422 n S) = n * A.w752167 t S := by
  induction n with
  | zero =>
    have h (ℓ : Nat.Primes) : A.w546686 ℓ (w016469 0 t) (w427422 0 S) = 0 :=
      w299091 ℓ (s := 0) (Subsingleton.elim _ _) _
    simp [w752167, h]
  | succ n ih =>
    have h := w514097 (w394761 ι n) (w394761 κ n) (t := Matrix.fromBlocks t 0 0 (w016469 n t))
      (t' := w016469 (n + 1) t) ?_ (w550236 S (w427422 n S))
    · rw [w980792 fun _ => S, w405772, ih] at h
      rw [h]
      push_cast
      ring
    · rintro (k | ⟨k, j⟩) (i | ⟨i, j'⟩) <;>
        simp [w394761, Matrix.blockDiagonal_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

theorem w602396 (n : ℕ) {S : A.M.Sub ι} (h : A.v968609 S) : A.v968609 (w427422 n S) := w929122 fun _ => h

theorem v463352.w424031 {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : v463352 S S') {α s : ℝ} (hs : A.w624801 S α s) :
    A.w624801 S' α s := by
  obtain ⟨e, rfl⟩ := h
  exact hs.v639631 e

theorem w051920 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} (hS : A.v968609 S) {r : ℝ}
    (hr : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ r) (n : ℕ) {α s : ℝ}
    (h : A.w624801 (w427422 n (w373349 g S)) (α - r) s) :
    A.w624801 (w427422 n S) α (s + n * A.v918804 g S - n * w522081 g) := by
  rw [← w930568] at h
  have := w624801.v388986 (α := α) (w988342 n hg) (fun p q hpq => (w309690 n hr p q hpq).trans (by simp)) h
  rwa [w481486, w553375, ENNReal.toReal_mul, ENNReal.toReal_natCast, ← w604224 (w537740 g hS)] at this

def w852642 (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : A.M.Sub (ι × Fin n ⊕ κ × Fin n) :=
  v639631 (Equiv.sumProdDistrib ι κ (Fin n)) (w427422 n S)

theorem w062633 (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : v463352 (w427422 n S) (w852642 n S) := ⟨_, rfl⟩

theorem w459327 (n : ℕ) {S : A.M.Sub (ι ⊕ κ)} (h : A.v968609 S) : A.v968609 (w852642 n S) :=
  w807091 _ (w602396 n h)

theorem w712173 (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) (x : ι × Fin n → A.M.W) (z : κ × Fin n → A.M.W) :
    Sum.elim x z ∈ (w852642 n S).1 ↔ ∀ j, Sum.elim (fun i => x (i, j)) (fun k => z (k, j)) ∈ S.1 := by
  rw [w852642, w805911, v089462]
  refine forall_congr' fun j => iff_of_eq ?_
  congr 1
  ext (i | k) <;> rfl

theorem w487297 (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : flat (w852642 n S) = w427422 n (flat S) :=
  w208474 fun x => by simp only [w799330, w712173, v089462]

theorem w519076 (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : w771921 (w852642 n S) = w427422 n (w771921 S) :=
  w208474 fun x => by
    simp only [w113936, w712173, v089462]
    constructor
    · rintro ⟨z, hz⟩ j
      exact ⟨_, hz j⟩
    · intro h
      choose z hz using h
      exact ⟨fun p => z p.2 p.1, hz⟩

theorem w699773 (n : ℕ) {S : A.M.Sub (ι ⊕ κ)} (h : A.v968609 S) :
    A.v918804 (w179921 _ _) (w852642 n S) = n * A.v918804 (w179921 ι κ) S := by
  rw [w604224 (w537740 _ (w459327 n h)), w604224 (w537740 _ h), w852642,
    w514097 _ (.refl _) (t := w016469 n (w179921 ι κ)), w481486, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rintro ⟨k, j⟩ ⟨i | i, j'⟩
  · by_cases hj : j' = j <;> by_cases hi : i = k <;> simp [w179921, Matrix.blockDiagonal_apply, hi, hj, Ne.symm]
  · simp [w179921, Matrix.blockDiagonal_apply]

end w674267
end v746865
end w357961
