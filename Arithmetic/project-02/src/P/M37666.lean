module

public import P.M93135

@[expose] public section

namespace w439130.w250134.w618655
open Polynomial w439130.V.w618655

private theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : v992012 g P) : v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem w611022 {σ : Type} {g a n : ℕ} {P : MvPolynomial σ ℤ} (hn : n ≤ 2 ^ a)
    (hP : v992012 g P) : v992012 (g + a) (n • P) := by
  refine ⟨(MvPolynomial.totalDegree_smul_le n P).trans (hP.1.trans (Nat.le_add_right g a)), ?_⟩
  calc ∑ e ∈ (n • P).support, ((n • P).coeff e).natAbs
      = ∑ e ∈ P.support, ((n • P).coeff e).natAbs := by
        refine Finset.sum_subset MvPolynomial.support_smul fun e _ he => ?_
        rw [MvPolynomial.notMem_support_iff.mp he, Int.natAbs_zero]
    _ = n * ∑ e ∈ P.support, (P.coeff e).natAbs := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [MvPolynomial.coeff_smul, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
    _ ≤ 2 ^ a * 2 ^ g := Nat.mul_le_mul hn hP.2
    _ = 2 ^ (g + a) := by rw [pow_add, mul_comm]

private theorem w263518 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) : g + g * g ≤ G' g := by
  obtain ⟨⟨-, w462571⟩, w571671⟩ := hG
  have w759487 : id ≤ G := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (w462571 b))
  calc g + g * g ≤ (g + 2) ^ 2 := by nlinarith
    _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G g := w462571 g
    _ ≤ G^[98] (G g) := Function.id_le_iterate_of_id_le w759487 98 (G g)
    _ = G^[99] g := (Function.iterate_succ_apply G 98 g).symm
    _ ≤ G' g := w571671 g

theorem w545314 : w502795 := by
  classical
  intro G G' hG τ F _ _ g w x ⟨ν, hν, ⟨j, hj⟩, hx⟩
  set f : MvPolynomial τ ℤ →+* F :=
    (MvPolynomial.aeval w : MvPolynomial τ ℤ →ₐ[ℤ] F).toRingHom with hf
  have heval : ∀ μ, w157710 w x μ = (μ.map f).eval x := fun μ => (eval_map f x).symm
  obtain ⟨P, hP⟩ : ∃ P, ν.map f = P := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, P.natDegree = d := ⟨_, rfl⟩
  have hP0 : P ≠ 0 := by
    rintro rfl
    exact hj (by simpa [hf] using congrArg (coeff · j) hP)
  have hlc : f (ν.coeff d) ≠ 0 := by
    rw [← coeff_map, hP, ← hd]
    exact leadingCoeff_ne_zero.mpr hP0
  have hPx : P.eval x = 0 := by rw [← hP, ← heval, hx]
  have w375690 : d ≤ g := hd ▸ hP ▸ (natDegree_map_le).trans hν.1
  have w110546 : 1 ≤ d := by
    refine Nat.one_le_iff_ne_zero.mpr fun h0 => hlc ?_
    rw [← coeff_map, hP, h0, ← hPx, eq_C_of_natDegree_eq_zero (hd.trans h0), eval_C, coeff_C_zero]
  have w918288 : ∀ k ≤ d,
      (derivative^[k] P).coeff (d - k) = (d.descFactorial k) • f (ν.coeff d) := by
    intro k hk
    rw [coeff_iterate_derivative, Nat.sub_add_cancel hk, ← hP, coeff_map]
  have w713276 : ∀ k ≤ d, (d.descFactorial k) • f (ν.coeff d) ≠ 0 := fun k hk =>
    smul_ne_zero (Nat.descFactorial_eq_zero_iff_lt.not.mpr (by omega)) hlc
  have w618224 : (derivative^[d] P).eval x ≠ 0 := by
    have w795580 : (derivative^[d] P).natDegree = 0 :=
      Nat.eq_zero_of_le_zero ((natDegree_iterate_derivative P d).trans (by omega))
    rw [eq_C_of_natDegree_eq_zero w795580, eval_C]
    simpa [Nat.sub_self] using (w918288 d le_rfl).trans_ne (w713276 d le_rfl)
  have hex : ∃ k, (derivative^[k + 1] P).eval x ≠ 0 := ⟨d - 1, by rwa [Nat.sub_add_cancel w110546]⟩
  obtain ⟨k, w453312, w532320, w578897⟩ : ∃ k < d, (derivative^[k] P).eval x = 0 ∧
      (derivative^[k + 1] P).eval x ≠ 0 := by
    refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
    · have := Nat.find_min' hex (show (derivative^[d - 1 + 1] P).eval x ≠ 0 by
        rwa [Nat.sub_add_cancel w110546])
      omega
    · rcases Nat.eq_zero_or_eq_succ_pred (Nat.find hex) with h | h
      · rw [h]; exact hPx
      · rw [h]; exact not_not.mp (Nat.find_min hex (h ▸ Nat.lt_succ_self _))
  obtain ⟨ν₁, w700417⟩ : ∃ ν₁ : Polynomial (MvPolynomial τ ℤ),
      ∀ i, ν₁.coeff i = if i ≤ d then ν.coeff i else 0 :=
    ⟨∑ i ∈ Finset.range (d + 1), C (ν.coeff i) * X ^ i, fun i => by
      simp⟩
  have w939051 : ν₁.map f = P := by
    ext i
    rw [coeff_map, w700417, ← hP, coeff_map]
    split_ifs with hi
    · rfl
    · rw [map_zero, ← coeff_map, coeff_eq_zero_of_natDegree_lt (by rw [hP, hd]; omega)]
  have w982504 : ∀ m, (derivative^[m] ν₁).map f = derivative^[m] P := fun m => by
    rw [← iterate_derivative_map, w939051]
  have w607594 : ν₁.natDegree ≤ d := natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
    rw [w700417, ite_eq_right_iff]
    exact fun h => absurd h (by omega)
  have hlead : f ((derivative^[k] ν₁).coeff (d - k)) ≠ 0 := by
    rw [← coeff_map, w982504, w918288 k w453312.le]
    exact w713276 k w453312.le
  have w083233 : (derivative^[k] ν₁).natDegree = d - k :=
    le_antisymm ((natDegree_iterate_derivative ν₁ k).trans (Nat.sub_le_sub_right w607594 k))
      (le_natDegree_of_ne_zero fun h => hlead (by rw [h, map_zero]))
  have w048693 := w263518 hG g
  refine ⟨derivative^[k] ν₁, ⟨by omega, fun i => ?_⟩, by omega, ?_, ?_, ?_⟩
  · rw [coeff_iterate_derivative, w700417]
    split_ifs with hi
    · refine w586498 w048693 (w611022 ?_ (hν.2 _))
      calc (i + k).descFactorial k ≤ (i + k) ^ k := Nat.descFactorial_le_pow _ _
        _ ≤ (2 ^ g) ^ k := Nat.pow_le_pow_left ((by omega : i + k ≤ g).trans
            Nat.lt_two_pow_self.le) k
        _ ≤ (2 ^ g) ^ g := Nat.pow_le_pow_right (by positivity) (by omega)
        _ = 2 ^ (g * g) := (pow_mul 2 g g).symm
    · rw [smul_zero]
      exact ⟨by simp, by simp⟩
  · rw [leadingCoeff, w083233]
    exact hlead
  · rw [heval, w982504, w532320]
  · rw [← Function.iterate_succ_apply' derivative, heval, w982504]
    exact w578897

end w439130.w250134.w618655
