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

abbrev w016469 (n : ℕ) (t : Matrix κ ι ℤ) : Matrix (κ × Fin n) (ι × Fin n) ℤ :=
  Matrix.blockDiagonal fun _ => t

omit [Fintype κ] in
theorem w753472 (n : ℕ) (t : Matrix κ ι ℤ) (x : ι × Fin n → A.M.W) (k : κ) (j : Fin n) :
    v089970 A.M.W (w837720 ℚ (w016469 n t)) x (k, j) = v089970 A.M.W (w837720 ℚ t) (fun i => x (i, j)) k := by
  simp [w357961.w830422, w016469, Matrix.blockDiagonal_apply, Fintype.sum_prod_type]

theorem w930568 (n : ℕ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    w373349 (w016469 n t) (w427422 n S) = w427422 n (w373349 t S) := by
  refine v747052.Sub.ext fun y => ?_
  simp only [v747052.Sub.v501117, v747052.Sub.v089462]
  constructor
  · rintro ⟨x, hx, rfl⟩ j
    exact ⟨_, hx j, funext fun k => (w753472 ..).symm⟩
  · intro h
    choose x hx hy using h
    exact ⟨fun p => x p.2 p.1, hx, funext fun p => (w753472 ..).trans (congrFun (hy p.2) p.1)⟩

omit [Fintype κ] in
theorem w988342 (n : ℕ) {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) :
    Function.Injective (w016469 n t).mulVec := by
  intro v w h
  funext ⟨i, j⟩
  exact congrFun (ht (funext fun k => by
    simpa [Matrix.mulVec, dotProduct, Matrix.blockDiagonal_apply, Fintype.sum_prod_type]
      using congrFun h (k, j))) i

omit [Fintype ι] [Fintype κ] in
theorem w309690 (n : ℕ) {t : Matrix κ ι ℤ} {r : ℝ}
    (ht : ∀ k i, t k i ≠ 0 → Real.log |(t k i : ℝ)| ≤ r) (p q) (h : w016469 n t p q ≠ 0) :
    Real.log |(w016469 n t p q : ℝ)| ≤ r := by
  simp only [w016469, Matrix.blockDiagonal_apply] at h ⊢
  split_ifs at h ⊢ <;> simp_all

theorem w553375 (n : ℕ) (t : Matrix κ ι ℤ) : w522081 (w016469 n t) = n * w522081 t := by
  rw [w522081, w522081, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Finset.card_filter, Fintype.sum_prod_type, w016469, Matrix.blockDiagonal_apply, ite_and]

theorem w514097 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ')
    {t : Matrix κ ι ℤ} {t' : Matrix κ' ι' ℤ} (h : ∀ k i, t' (f k) (e i) = t k i) (S : A.M.Sub ι) :
    A.w752167 t' (v639631 e S) = A.w752167 t S := by
  obtain rfl : t' = t.submatrix f.symm e.symm := by
    ext k i
    simpa using h (f.symm k) (e.symm i)
  simp [v746865.w752167, v746865.w018713]

theorem w405772 (t : Matrix κ ι ℤ) (t' : Matrix ν μ ℤ) (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    A.w752167 (Matrix.fromBlocks t 0 0 t') (w550236 S S') = A.w752167 t S + A.w752167 t' S' := by
  simp [v746865.w752167, v746865.w370578, mul_add, ENNReal.tsum_add]

theorem w481486 (n : ℕ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.w752167 (w016469 n t) (w427422 n S) = n * A.w752167 t S := by
  induction n with
  | zero =>
    classical
    have h0 : (0 : Matrix (ι × Fin 0) (κ × Fin 0) ℤ) * w016469 0 t = 1 := Subsingleton.elim _ _
    simp [v746865.w752167, v746865.w299091 _ h0]
  | succ n ih =>
    let E := fun μ : Type => (⟨Sum.elim (·, 0) fun p => (p.1, p.2.succ),
      fun p => p.2.cases (.inl p.1) fun j => .inr (p.1, j), by rintro (_ | _) <;> rfl,
      fun ⟨_, j⟩ => j.cases rfl fun _ => rfl⟩ : μ ⊕ μ × Fin n ≃ μ × Fin (n + 1))
    have hE : v639631 (E ι) (w550236 S (w427422 n S)) = w427422 (n + 1) S := v747052.Sub.ext fun x => by
      simp only [w674267.w805911, v747052.Sub.w509559, w674267.v089462, Fin.forall_fin_succ]
      rfl
    rw [← hE, w514097 (E ι) (E κ) (t := Matrix.fromBlocks t 0 0 (w016469 n t)) ?_, w405772, ih]
    · push_cast
      ring
    · rintro (k | ⟨k, j⟩) (i | ⟨i, j'⟩) <;>
        simp [E, w016469, Matrix.blockDiagonal_apply, (Fin.succ_ne_zero _).symm]

theorem w602396 (n : ℕ) {S : A.M.Sub ι} (h : A.v968609 S) : A.v968609 (w427422 n S) :=
  v746865.w929122 fun _ => h

theorem v463352.w424031 {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : v463352 S S') {α s : ℝ}
    (hs : A.w624801 S α s) : A.w624801 S' α s := by
  obtain ⟨e, rfl⟩ := h
  exact hs.v639631 e

theorem w051920 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι}
    (hS : A.v968609 S) {r : ℝ} (hr : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ r) (n : ℕ) {α s : ℝ}
    (h : A.w624801 (w427422 n (w373349 g S)) (α - r) s) :
    A.w624801 (w427422 n S) α (s + n * A.v918804 g S - n * w522081 g) := by
  rw [← w930568] at h
  have := w624801.v388986 (α := α) (w988342 n hg) (by simpa using w309690 n hr) h
  rwa [w481486, w553375, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ← v746865.w604224 (v746865.w537740 g hS)] at this

def w852642 (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : A.M.Sub (ι × Fin n ⊕ κ × Fin n) :=
  v639631 (Equiv.sumProdDistrib ι κ (Fin n)) (w427422 n S)

theorem w062633 (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : v463352 (w427422 n S) (w852642 n S) :=
  ⟨_, rfl⟩

theorem w459327 (n : ℕ) {S : A.M.Sub (ι ⊕ κ)} (h : A.v968609 S) : A.v968609 (w852642 n S) :=
  v746865.w807091 _ (w602396 n h)

theorem w712173 (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) (x : ι × Fin n → A.M.W)
    (z : κ × Fin n → A.M.W) : Sum.elim x z ∈ (w852642 n S).1 ↔
      ∀ j, Sum.elim (fun i => x (i, j)) (fun k => z (k, j)) ∈ S.1 := by
  simp only [w852642, w674267.w805911, w674267.v089462]
  congr! 2
  ext (_ | _) <;> rfl

theorem w487297 (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : flat (w852642 n S) = w427422 n (flat S) :=
  v747052.Sub.ext fun x => by
    simp only [w674267.w799330, w712173, w674267.v089462]

theorem w519076 (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) :
    w771921 (w852642 n S) = w427422 n (w771921 S) :=
  v747052.Sub.ext fun x => by
    rw [w674267.v501117]
    simp only [w852642, w674267.w805911, w674267.v089462]
    simp only [w674267.v501117, w674267.w655294]
    refine ⟨fun ⟨y, hy, hx⟩ j => ⟨_, hy j, hx ▸ rfl⟩, fun h => ?_⟩
    choose w hw hx using h
    exact ⟨Sum.elim (fun p => w p.2 (.inl p.1)) fun p => w p.2 (.inr p.1),
      fun j => by convert hw j using 1; ext (_ | _) <;> rfl, funext fun p => congrFun (hx p.2) p.1⟩

theorem w699773 (n : ℕ) {S : A.M.Sub (ι ⊕ κ)} (h : A.v968609 S) :
    A.v918804 (w179921 _ _) (w852642 n S) = n * A.v918804 (w179921 ι κ) S := by
  rw [v746865.w604224 (v746865.w537740 _ (w459327 n h)), w852642,
    w514097 (Equiv.sumProdDistrib _ _ _) (.refl _) (t := w016469 n (w179921 ι κ)) ?_, w481486]
  · simp [v746865.w604224 (v746865.w537740 _ h)]
  rintro ⟨a, j⟩ ⟨b | b, j'⟩ <;> simp only [w179921, w016469, Matrix.blockDiagonal_apply] <;>
    split_ifs <;> simp_all [Equiv.sumProdDistrib]

end w674267
end v746865
end w357961
