module
public import P.M61311

@[expose] public section

noncomputable section

namespace w387988

open Finset

private lemma w991866 {n s : ℕ}
    {G : Fin s → MvPolynomial (Fin n) ℤ} (hG : w456105 G) : ∃ j, G j ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  have h0 : IsUnit (0 : MvPolynomial (Fin n) ℚ) := hG 0 fun i => by simp [h i]
  exact not_isUnit_zero h0

private lemma w232602 : w296610 0 := by
  intro s G hG η _
  obtain ⟨j, hj⟩ := w991866 hG
  set c : ℤ := (G j).coeff 0 with hc
  have hc0 : c ≠ 0 := by
    intro h
    apply hj
    rw [MvPolynomial.eq_C_of_isEmpty (G j), ← hc, h, map_zero]
  have heval : ∀ x : Fin 0 → ℤ, MvPolynomial.eval x (G j) = c := by
    intro x
    rw [MvPolynomial.eq_C_of_isEmpty (G j), MvPolynomial.eval_C]
  refine ⟨(c.natAbs : ℝ) + 1, fun z hz => ⟨0, fun X _ a b _ => ?_⟩⟩
  have w333658 : (0 : ℝ) < z := by exact_mod_cast hz
  have hcard0 : (0 : ℝ) ≤ #(Icc a b) := Nat.cast_nonneg _
  by_cases w725415 : w505408 G z a b = 0
  · rw [w725415, Nat.cast_zero]
    positivity
  · classical
    have w713276 : (filter (fun x => ∃ p : ℕ, p.Prime ∧ z < p ∧
        ∀ i, (p : ℤ) ∣ MvPolynomial.eval x (G i)) (Icc a b)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      apply w725415
      unfold w505408
      convert congrArg Finset.card h
      simp
    obtain ⟨x, hx⟩ := w713276
    obtain ⟨_, p, _, w042980, hdvd⟩ := Finset.mem_filter.1 hx
    have hpc : (p : ℤ) ∣ c := heval x ▸ hdvd j
    have w876976 : p ≤ c.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.2 hc0) (Int.natCast_dvd.1 hpc)
    have w100591 : (z : ℝ) ≤ c.natAbs := by exact_mod_cast (w042980.trans_le w876976).le
    have w502249 : 1 ≤ ((c.natAbs : ℝ) + 1) / z := by
      rw [le_div_iff₀ w333658]
      linarith
    have hle : (w505408 G z a b : ℝ) ≤ #(Icc a b) := by
      unfold w505408
      exact_mod_cast Finset.card_filter_le _ _
    calc (w505408 G z a b : ℝ) ≤ #(Icc a b) := hle
      _ = 1 * #(Icc a b) := (one_mul _).symm
      _ ≤ ((c.natAbs : ℝ) + 1) / z * #(Icc a b) :=
        mul_le_mul_of_nonneg_right w502249 hcard0

theorem w994410 : w482698 := by
  intro w424931 n
  induction n with
  | zero => exact w232602
  | succ n ih => exact w424931 n ih

end w387988
