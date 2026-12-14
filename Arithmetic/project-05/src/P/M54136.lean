import P.M06603

namespace w439130.v861911

namespace w382187

variable {μ ν F : Type} [Field F]

theorem w344683 {r : ℕ} (M : Matrix μ ν F) (a : Fin r → μ) (b : Fin r → ν)
    (h : (M.submatrix a b).det ≠ 0) : Function.Injective a := by
  intro i j hij
  by_contra w713276
  exact h (Matrix.det_zero_of_row_eq w713276 (by ext k; simp [hij]))

theorem w150238 {r : ℕ} (M : Matrix μ ν F) (a : Fin r → μ) (b : Fin r → ν)
    (h : (M.submatrix a b).det ≠ 0) : Function.Injective b := by
  intro i j hij
  by_contra w713276
  exact h (Matrix.det_zero_of_column_eq w713276 (by intro k; simp [hij]))

theorem w666162 {r : ℕ} (M : Matrix μ ν F) (i : μ) (a : Fin r → μ) (c : Fin (r + 1) → ν) :
    (M.submatrix (Fin.cons i a) c).det =
      ∑ k, M i (c k) * ((-1) ^ (k : ℕ) * (M.submatrix a (c ∘ k.succAbove)).det) := by
  rw [Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hrows : (Fin.cons i a : Fin (r + 1) → μ) ∘ Fin.succ = a := funext fun k => Fin.cons_succ _ _ _
  simp only [Matrix.submatrix_apply, Fin.cons_zero, Matrix.submatrix_submatrix, hrows]
  ring

end w382187

open w382187 in
theorem w947997 : w382187 := by
  classical
  intro μ ν F _ _ _ M hcard
  let Q : ℕ → Prop := fun n => ∃ (a : Fin n → μ) (b : Fin n → ν), (M.submatrix a b).det ≠ 0
  have w307765 : Q 0 := ⟨Fin.elim0, Fin.elim0, by simp [Matrix.det_isEmpty]⟩
  set r := Nat.findGreatest Q (Fintype.card μ) with hr
  have w858070 : r ≤ Fintype.card μ := Nat.findGreatest_le _
  obtain ⟨a, b, hab⟩ : Q r := Nat.findGreatest_spec (Nat.zero_le _) w307765
  have hmax : ∀ (a' : Fin (r + 1) → μ) (b' : Fin (r + 1) → ν), (M.submatrix a' b').det = 0 := by
    intro a' b'
    by_contra w713276
    have hle : r + 1 ≤ Fintype.card μ := by
      simpa using Fintype.card_le_of_injective a' (w344683 M a' b' w713276)
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self r) hle ⟨a', b', w713276⟩
  have hb := w150238 M a b hab
  obtain ⟨w271445, hj0⟩ : ∃ w271445, w271445 ∉ Set.range b := by
    by_contra h
    push Not at h
    have : Fintype.card ν ≤ r := by simpa using Fintype.card_le_of_surjective b fun j => h j
    omega
  set c : Fin (r + 1) → ν := Fin.cons w271445 b with w839225
  have hc : Function.Injective c := Fin.cons_injective_iff.2 ⟨hj0, hb⟩
  set w : Fin (r + 1) → F := fun k => (-1) ^ (k : ℕ) * (M.submatrix a (c ∘ k.succAbove)).det with w381514
  set u : ν → F := fun j => ∑ k, if c k = j then w k else 0 with w657862
  have hu : ∀ k, u (c k) = w k := by intro k; simp [w657862, hc.eq_iff]
  refine ⟨r, u, w858070, ?_, ?_, ?_⟩
  · intro h0
    have hcols : c ∘ Fin.succ = b := funext fun k => by simp [w839225]
    have h1 := hu 0
    rw [h0] at h1
    apply hab
    simpa [w381514, hcols] using h1.symm
  · ext i
    have w354342 := w666162 M i a c
    rw [hmax] at w354342
    simp only [Matrix.mulVec, dotProduct, w657862, Finset.mul_sum, Pi.zero_apply]
    rw [Finset.sum_comm]
    refine Eq.trans ?_ w354342.symm
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_ite, w381514]
  · intro j
    by_cases hj : ∃ k, c k = j
    · obtain ⟨k, rfl⟩ := hj
      right
      refine ⟨a, c ∘ k.succAbove, ?_⟩
      rw [hu k]
      rcases neg_one_pow_eq_or F (k : ℕ) with h | h <;> simp [w381514, h]
    · left
      push Not at hj
      simp [w657862, hj]

end w439130.v861911
