module

public import P.M03648
public import P.M21302
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

noncomputable section

namespace w439130.w611278.w960669.w795571.v612257

open MvPolynomial w439130.V.w618655 w439130.w364882.w006047

private theorem w418678 {σ : Type} {N : ℕ} (M : Matrix (Fin N) (Fin N) (MvPolynomial σ ℤ))
    (c : Fin N → ℕ) (wt : ℕ)
    (h : ∀ i j, M i j = 0 ∨ ((i : ℕ) ≤ c j ∧ (M i j).IsHomogeneous ((c j - i) * wt))) :
    M.det.IsHomogeneous ((∑ j, c j - ∑ j : Fin N, (j : ℕ)) * wt) := by
  rw [Matrix.det_apply]
  refine IsHomogeneous.sum _ _ _ fun τ _ => ?_
  rw [Units.smul_def]
  refine (mem_homogeneousSubmodule _ _).mp (Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).mpr ?_))
  by_cases h0 : ∃ i, M (τ i) i = 0
  · obtain ⟨i, hi⟩ := h0
    rw [show ∏ j, M (τ j) j = 0 from Finset.prod_eq_zero (Finset.mem_univ i) hi]
    exact isHomogeneous_zero _ _ _
  · push_neg at h0
    have hle : ∀ i, ((τ i : Fin N) : ℕ) ≤ c i := fun i => ((h (τ i) i).resolve_left (h0 i)).1
    have w795580 : ∑ i, (c i - (τ i : ℕ)) * wt = (∑ j, c j - ∑ j : Fin N, (j : ℕ)) * wt := by
      rw [← Finset.sum_mul]
      congr 1
      have h1 : ∑ i, (c i - (τ i : ℕ)) + ∑ i, ((τ i : Fin N) : ℕ) = ∑ j, c j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hle i)
      have h2 : ∑ i, ((τ i : Fin N) : ℕ) = ∑ j : Fin N, (j : ℕ) :=
        Equiv.sum_comp τ (fun j : Fin N => (j : ℕ))
      omega
    rw [← w795580]
    exact IsHomogeneous.prod _ _ _ fun i _ => ((h (τ i) i).resolve_left (h0 i)).2

private theorem w383162 {σ : Type} (f g : Polynomial (MvPolynomial σ ℤ)) (m n wt : ℕ)
    (hf : ∀ k ≤ m, (f.coeff k).IsHomogeneous ((m - k) * wt))
    (hg : ∀ k ≤ n, (g.coeff k).IsHomogeneous ((n - k) * wt)) :
    (f.resultant g m n).IsHomogeneous (m * n * wt) := by
  have key := w418678 (Polynomial.sylvester f g m n)
    (Fin.addCases (fun j : Fin m => n + (j : ℕ)) (fun j : Fin n => m + (j : ℕ))) wt ?_
  · have hsum : ∑ j, (Fin.addCases (fun j : Fin m => n + (j : ℕ)) (fun j : Fin n => m + (j : ℕ)) :
        Fin (m + n) → ℕ) j - ∑ j : Fin (m + n), (j : ℕ) = m * n := by
      rw [Fin.sum_univ_add, Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right, Fin.val_castAdd, Fin.val_natAdd,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hmn : m * n = n * m := Nat.mul_comm m n
      omega
    rw [hsum] at key
    exact key
  · intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc]
      split_ifs with hij
      · obtain ⟨h1, h2⟩ := hij
        refine Or.inr ⟨by omega, ?_⟩
        rw [show n + (j : ℕ) - i = n - (i - j) by omega]
        exact hg _ (by omega)
      · exact Or.inl rfl
    | right j =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc]
      split_ifs with hij
      · obtain ⟨h1, h2⟩ := hij
        refine Or.inr ⟨by omega, ?_⟩
        rw [show m + (j : ℕ) - i = m - (i - j) by omega]
        exact hf _ (by omega)
      · exact Or.inl rfl

public theorem w113248 : w993573 := by
  intro σ s wt F _ hb hhom
  refine ⟨w383162 F (Polynomial.derivative F) _ _ wt hhom fun k hk => ?_, ?_⟩
  · rw [Polynomial.coeff_derivative]
    by_cases w578897 : k + 1 ≤ F.natDegree
    · have hcast : ((k : MvPolynomial σ ℤ) + 1) = C ((k + 1 : ℕ) : ℤ) := by
        rw [map_natCast, Nat.cast_succ]
      rw [hcast, show F.natDegree - 1 - k = F.natDegree - (k + 1) by omega, ← add_zero ((_ - _) * wt)]
      exact (hhom (k + 1) w578897).mul (isHomogeneous_C σ _)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
      exact isHomogeneous_zero _ _ _
  · classical
    have hn : F.natDegree ≤ s := hb.1
    have hc : ∀ k, v992012 s (F.coeff k) := hb.2
    have hentry : ∀ i j, v992012 (2 * s) (Polynomial.sylvester F (Polynomial.derivative F)
        F.natDegree (F.natDegree - 1) i j) := by
      intro i j
      rcases w516890 F (Polynomial.derivative F) _ _ i j with h | ⟨k, h⟩ | ⟨k, h⟩ <;> rw [h]
      · exact w231464 _
      · exact w814784 (by omega) (hc k)
      · rw [Polynomial.coeff_derivative]
        by_cases hk : k + 1 ≤ F.natDegree
        · have hcast : ((k : MvPolynomial σ ℤ) + 1) = C ((k + 1 : ℕ) : ℤ) := by
            rw [map_natCast, Nat.cast_succ]
          rw [hcast, two_mul]
          refine w248387 (hc _) (w191211 _ ?_)
          rw [Int.natAbs_natCast]
          exact (hk.trans hn).trans Nat.lt_two_pow_self.le
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
          exact w231464 _
    have w557112 := w975226 _ hentry
    rw [Fintype.card_fin] at w557112
    unfold Polynomial.resultant
    refine w814784 ?_ w557112
    calc (F.natDegree + (F.natDegree - 1)) * (2 * s + (F.natDegree + (F.natDegree - 1)))
        ≤ (2 * s) * (2 * s + 2 * s) := Nat.mul_le_mul (by omega) (by omega)
      _ = 8 * s ^ 2 := by ring

end w439130.w611278.w960669.w795571.v612257
