module
public import P.M77135

@[expose] public section

noncomputable section
namespace w439130.V.w972680

open Matrix

def w020237 {K : Type} {s : ℕ} (M N : Matrix (Fin s) (Fin s) K) (π : Equiv.Perm (Fin s)) (k : ℕ) :
    Matrix (Fin s) (Fin s) K :=
  Matrix.of fun a i : Fin s => if (i : ℕ) < k then M a (π i) else N a i

theorem w202053 {K : Type} [Field K] {s : ℕ} (A M : Matrix (Fin s) (Fin s) K)
    (hA : A.det ≠ 0) (hM : M.det ≠ 0) (k : Fin s) : ∃ j, (A.updateCol k fun a => M a j).det ≠ 0 := by
  by_contra w713276
  have h : ∀ j, (A.updateCol k fun a => M a j).det = 0 := fun j => by
    by_contra hj
    exact w713276 ⟨j, hj⟩
  have w908846 : ∀ j, (A.adjugate * M) k j = 0 := by
    intro j
    rw [← h j, ← cramer_apply, cramer_eq_adjugate_mulVec]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have w579418 := det_eq_zero_of_row_eq_zero k w908846
  rw [det_mul, det_adjugate] at w579418
  exact mul_ne_zero (pow_ne_zero _ hA) hM w579418

theorem w848802 {K : Type} [CommRing K] {s : ℕ} (A : Matrix (Fin s) (Fin s) K) (k i : Fin s)
    (hik : i ≠ k) (v : Fin s → K) (w573381 : ∀ a, A a i = v a) : (A.updateCol k v).det = 0 :=
  det_zero_of_column_eq hik fun a => by rw [updateCol_ne hik, updateCol_self, w573381]

theorem w160958 {K : Type} [Field K] {s : ℕ} (M N : Matrix (Fin s) (Fin s) K)
    (hM : M.det ≠ 0) (hN : N.det ≠ 0) :
    ∀ k ≤ s, ∃ π : Equiv.Perm (Fin s), ∀ k' ≤ k, (w020237 M N π k').det ≠ 0 := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨1, fun k' hk' => ?_⟩
    obtain rfl := Nat.le_zero.mp hk'
    have hN' : w020237 M N 1 0 = N := by
      ext a i
      simp [w020237]
    rw [hN']
    exact hN
  | succ k ih =>
    intro hk
    obtain ⟨π, hπ⟩ := ih (Nat.le_of_succ_le hk)
    let w219224 : Fin s := ⟨k, Nat.lt_of_succ_le hk⟩
    have w058584 : (w219224 : ℕ) = k := rfl
    obtain ⟨j, hj⟩ := w202053 (w020237 M N π k) M (hπ k le_rfl) hM w219224
    obtain ⟨m, hm⟩ : ∃ m, π m = j := ⟨π.symm j, π.apply_symm_apply j⟩
    have w062960 : k ≤ (m : ℕ) := by
      by_contra hle
      have hlt : (m : ℕ) < k := by omega
      apply hj
      refine w848802 _ w219224 m (fun h => ?_) _ fun a => ?_
      · have := congrArg Fin.val h
        omega
      · simp [w020237, hlt, hm]
    have w789555 : ∀ i : Fin s, (i : ℕ) < k → (π * Equiv.swap w219224 m) i = π i := by
      intro i hi
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
      · intro h
        have := congrArg Fin.val h
        omega
      · intro h
        have := congrArg Fin.val h
        omega
    refine ⟨π * Equiv.swap w219224 m, fun k' hk' => ?_⟩
    rcases Nat.lt_or_eq_of_le hk' with hlt | rfl
    · have heq : w020237 M N (π * Equiv.swap w219224 m) k' = w020237 M N π k' := by
        ext a i
        simp only [w020237, of_apply]
        split_ifs with h
        · rw [w789555 i (by omega)]
        · rfl
      rw [heq]
      exact hπ k' (by omega)
    · have heq : w020237 M N (π * Equiv.swap w219224 m) (k + 1) =
          (w020237 M N π k).updateCol w219224 fun a => M a j := by
        ext a i
        by_cases hi : i = w219224
        · subst hi
          simp [w020237, w058584, hm]
        · rw [updateCol_ne hi]
          simp only [w020237, of_apply]
          have hik : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
          by_cases hlt : (i : ℕ) < k
          · simp [hlt, show (i : ℕ) < k + 1 by omega, w789555 i hlt]
          · simp [hlt, show ¬ (i : ℕ) < k + 1 by omega]
      rw [heq]
      exact hj

theorem w383526 : w573061 := by
  intro K _ s M N hM hN
  obtain ⟨π, hπ⟩ := w160958 M N hM hN s le_rfl
  refine ⟨π, fun k => ?_⟩
  change (w020237 M N π k).det ≠ 0
  rcases le_or_gt k s with hk | hk
  · exact hπ k hk
  · have heq : w020237 M N π k = w020237 M N π s := by
      ext a i
      simp [w020237, lt_trans i.isLt hk]
    rw [heq]
    exact hπ s le_rfl

end w439130.V.w972680
