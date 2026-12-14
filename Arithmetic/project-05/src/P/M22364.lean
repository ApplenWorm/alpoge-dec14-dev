module
public import P.M43861
public import P.M05909

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

def w937159 : Prop := ∀ κ C : ℝ, κ < 3 → ¬ w387988.w729694 4 κ C

theorem w658676 {A : ℕ → ℕ → ℕ → ℕ} (hN : w518217 A) (w512847 : w430728)
    (h2 : w418874) (n t : ℕ) (hn : 2 ≤ n) :
    w387988.w729694 (n + 1) ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) (Real.exp (A n 1 t)) := by
  intro a hsum hgcd w867565 i
  have w713276 : ∀ j, a j ≠ 0 := by
    intro j hj
    have := w867565 {j} (Finset.singleton_nonempty j) (by
      intro h; have := congrArg Finset.card h; simp at this <;> omega)
    simp [hj] at this
  obtain ⟨hH, hU, hR, hle⟩ := w512847 n a hgcd w713276
  have w707410 : ∑ j, (a j : ℚ) = 0 := by exact_mod_cast hsum
  have w888622 : w820413 (fun j => (a j : ℚ)) := by
    intro I hI w593586 h
    apply w867565 I hI w593586
    simp only at h
    exact_mod_cast h
  have key := hN n 1 t hn ℚ (Module.finrank_self ℚ) (fun j => (a j : ℚ)) w707410 w888622
  rw [hH, h2.2] at key
  have w062432 : w351061.w856042 ((∏ j, a j).natAbs) = w182909 (∏ j, (a j).natAbs) := by
    have : (∏ j, a j).natAbs = ∏ j, (a j).natAbs := map_prod Int.natAbsHom a Finset.univ
    rw [this]; rfl
  rw [w062432]
  have hr0 : (0 : ℝ) < w182909 (∏ j, (a j).natAbs) := by linarith
  have w532320 : (0 : ℝ) ≤ (n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1) := by positivity
  have hai : (1 : ℝ) ≤ |(a i : ℝ)| := by exact_mod_cast Int.one_le_abs (w713276 i)
  have hsup : 0 < w646365 a := lt_of_lt_of_le (by linarith) (hle i)
  have hU' := mul_le_mul_of_nonneg_left hU w532320
  calc |(a i : ℝ)| ≤ w646365 a := hle i
    _ = Real.exp (Real.log (w646365 a)) := (Real.exp_log hsup).symm
    _ ≤ Real.exp ((A n 1 t : ℝ) + ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) *
          Real.log (w182909 (∏ j, (a j).natAbs) : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (A n 1 t) * (w182909 (∏ j, (a j).natAbs) : ℝ) ^ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) := by
          rw [Real.exp_add, Real.rpow_def_of_pos hr0, mul_comm (Real.log _)]

end w439130.v447140.v804606
