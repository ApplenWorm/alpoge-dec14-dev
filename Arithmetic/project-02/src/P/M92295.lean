import P.M96740

noncomputable section

open Set Polynomial

namespace w439130.w705092.w823593.w827112

variable {k d : ℕ}

theorem w874483 (hk : 0 < k) (u : w209440 k d) (T : ℂ) : (u.F T).Monic ∧ (u.F T).natDegree = k := by
  set q : ℂ[X] := -C (T ^ (k + 1)) + ∑ p : v167553 k, C (u.1 p * T ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ) with hq
  have hmem : q ∈ degreeLT ℂ k := by
    refine Submodule.add_mem _ (Submodule.neg_mem _ ?_) (Submodule.sum_mem _ fun p _ => ?_)
    · rw [mem_degreeLT]
      exact (degree_C_le).trans_lt (by exact_mod_cast hk)
    · rw [mem_degreeLT]
      exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast p.1.2.isLt)
  rw [mem_degreeLT] at hmem
  have hF : u.F T = X ^ k + q := by
    simp only [w209440.F, hq]; ring
  have w795580 : q.degree < (X ^ k : ℂ[X]).degree := by rwa [degree_X_pow]
  rw [hF]
  exact ⟨(monic_X_pow k).add_of_left w795580, by rw [natDegree_add_eq_left_of_degree_lt w795580, natDegree_X_pow]⟩

theorem w301692 (u : w209440 k d) (T Y : ℂ) : (u.F T).eval Y =
    Y ^ k - T ^ (k + 1) + ∑ p : v167553 k, u.1 p * T ^ (p.1.1 : ℕ) * Y ^ (p.1.2 : ℕ) := by
  simp [w209440.F, eval_finsetSum]

theorem w718693 (u : w209440 k d) (T : ℂ) :
    ¬(u.F T).Separable ↔ ∃ Y, (u.F T).IsRoot Y ∧ (derivative (u.F T)).IsRoot Y := by
  rw [Separable, isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℂ) (K := ℂ)]
  simp [IsRoot, coe_aeval_eq_eval]

private def w203375 (u : w209440 k d) : ℂ[X][X] :=
  X ^ k - C (X ^ (k + 1)) + ∑ p : v167553 k, C (C (u.1 p) * X ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)

private theorem w152044 (u : w209440 k d) (T : ℂ) : (w203375 u).map (evalRingHom T) = u.F T := by
  simp [w203375, w209440.F, Polynomial.map_sum]

theorem w057333 (hk : 0 < k) (u : w209440 k d) (h : ∃ T, (u.F T).Separable) :
    {T | ¬(u.F T).Separable}.Finite := by
  set R : ℂ[X] := resultant (w203375 u) (derivative (w203375 u)) k (k - 1)
  have hR : ∀ T, R.eval T = 0 ↔ ¬(u.F T).Separable := by
    intro T
    have h1 : R.eval T = resultant (u.F T) (derivative (u.F T)) k (k - 1) := by
      rw [← w152044 u T, derivative_map, resultant_map_map, coe_evalRingHom]
    obtain ⟨hm, hd⟩ := w874483 hk u T
    have h2 : resultant (u.F T) (derivative (u.F T)) k (k - 1) =
        resultant (u.F T) (derivative (u.F T)) := by
      rw [natDegree_derivative, hd]
    rw [h1, h2, resultant_eq_zero_iff, Separable]
    simp [hm.ne_zero]
  obtain ⟨T₀, hT₀⟩ := h
  have w221876 : R ≠ 0 := by
    intro h0
    exact (hR T₀).1 (by rw [h0, eval_zero]) hT₀
  refine (finite_setOfPred_isRoot w221876).subset fun T hT => ?_
  exact (hR T).2 hT

end w439130.w705092.w823593.w827112
