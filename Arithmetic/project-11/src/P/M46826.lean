import Mathlib.LinearAlgebra.Matrix.Adjugate

section

namespace w403962.w636955

open Matrix

variable {K : Type} {s : ℕ}

private def w020237 (M N : Matrix (Fin s) (Fin s) K) (π : Equiv.Perm (Fin s))
    (k : ℕ) : Matrix (Fin s) (Fin s) K :=
  of fun a i : Fin s => if (i : ℕ) < k then M a (π i) else N a i

private theorem w202053 [Field K] {A M : Matrix (Fin s) (Fin s) K}
    (hA : A.det ≠ 0) (hM : M.det ≠ 0) (k : Fin s) :
    ∃ j, (A.updateCol k fun a => M a j).det ≠ 0 := by
  by_contra! h
  have w908846 : ∀ j, (A.adjugate * M) k j = 0 := fun j => by
    rw [← h j, ← cramer_apply, cramer_eq_adjugate_mulVec]
    simp [mul_apply, mulVec, dotProduct]
  have := det_eq_zero_of_row_eq_zero k w908846
  rw [det_mul, det_adjugate] at this
  exact mul_ne_zero (pow_ne_zero _ hA) hM this

private theorem w160958 [Field K] {M N : Matrix (Fin s) (Fin s) K}
    (hM : M.det ≠ 0) (hN : N.det ≠ 0) :
    ∀ k ≤ s, ∃ π : Equiv.Perm (Fin s), ∀ k' ≤ k, (w020237 M N π k').det ≠ 0 := by
  intro k
  induction k with
  | zero =>
    refine fun _ => ⟨1, fun k' hk' => ?_⟩
    obtain rfl := Nat.le_zero.mp hk'
    convert hN using 2
    ext a i
    simp [w020237]
  | succ k ih =>
    intro hk
    obtain ⟨π, hπ⟩ := ih (by omega)
    obtain ⟨c, hc⟩ : ∃ c : Fin s, (c : ℕ) = k := ⟨⟨k, hk⟩, rfl⟩
    obtain ⟨j, hj⟩ := w202053 (hπ k le_rfl) hM c
    obtain ⟨m, rfl⟩ : ∃ m, π m = j := ⟨π.symm j, π.apply_symm_apply j⟩
    have w062960 : k ≤ (m : ℕ) := by
      by_contra! hlt
      have w171211 : m ≠ c := fun h => by omega
      refine hj (det_zero_of_column_eq w171211 fun a => ?_)
      simp [w020237, updateCol_ne w171211, hlt]
    have w789555 : ∀ i : Fin s, (i : ℕ) < k → (π * Equiv.swap c m) i = π i := fun i hi => by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    refine ⟨π * Equiv.swap c m, fun k' hk' => ?_⟩
    rcases Nat.lt_or_eq_of_le hk' with hlt | rfl
    · convert hπ k' (by omega) using 2
      ext a i
      simp only [w020237, of_apply]
      split_ifs with h
      · rw [w789555 i (by omega)]
      · rfl
    · convert hj using 2
      ext a i
      rcases eq_or_ne i c with rfl | hi
      · simp [w020237, hc]
      · have hik : (i : ℕ) ≠ k := fun h => hi (Fin.ext (h.trans hc.symm))
        by_cases hlt : (i : ℕ) < k
        · simp [w020237, updateCol_ne hi, hlt, hlt.le,
            Equiv.swap_apply_of_ne_of_ne hi (show i ≠ m by omega)]
        · simp [w020237, updateCol_ne hi, hlt, show ¬ (i : ℕ) ≤ k by omega]

theorem w430523 {K : Type} [Field K] {s : ℕ}
    (M N : Matrix (Fin s) (Fin s) K)
    (hM : M.det ≠ 0) (hN : N.det ≠ 0) : ∃ π : Equiv.Perm (Fin s), ∀ k : ℕ,
      (Matrix.of fun a i : Fin s => if (i : ℕ) < k then M a (π i) else N a i).det ≠ 0 := by
  obtain ⟨π, hπ⟩ := w160958 hM hN s le_rfl
  refine ⟨π, fun k => ?_⟩
  rcases le_or_gt k s with hk | hk
  · exact hπ k hk
  · convert hπ s le_rfl using 2
    ext a i
    simp [w020237, lt_trans i.isLt hk]

end w403962.w636955
