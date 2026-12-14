import P.M14858
import P.M54676
import P.M32220

noncomputable section

namespace w439130.w902588.w526801

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

theorem w202198 : w517940 := by
  intro hC w775492 w301784 L K _ _ _ _ X E φ e ζ d s hP
  obtain ⟨-, hp1, hA⟩ := w301784 L K X
  have hI := hC.w335429
  have w683248 : ∀ n : ℕ, pull X φ ^ n = pull X (φ ^ n) := fun n => ((hA φ φ).2.2.1 n).2.symm
  have w428092 : ∀ v ∈ X.R 2 E, pull X φ v ∈ X.R 2 E := by
    intro v w573381
    unfold Frame.R at w573381 ⊢
    rw [hI] at w573381 ⊢
    intro P
    obtain ⟨P0, rfl⟩ := (hA φ φ).2.2.2.1.2 P
    by_cases w961853 : v = 0
    · left; rw [w961853, map_zero]
    have h1 := ((w775492 L K K X X φ).2.2 P0 (v089970 φ P0) rfl).1 v w961853
    have h2 := w573381 P0
    rw [P0.w428718 w961853] at h2
    right
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h2 ⊢
    rw [hP.inv P0]
    change _ ≤ (v089970 φ P0).v121985 (φ v * X.D (φ X.x) ^ 2)
    linarith
  have w795580 : ((2 : ℤ) • X.K + E).v957260 = 2 * (w236986 L K : ℤ) - 2 + d := by
    rw [v211053.w763942, v211053.w276862, hC.w350606 L K X, hP.card]
    have := congrArg (Nat.cast : ℕ → ℤ) hP.deg
    push_cast at this
    linarith
  have hst := hP.w050415
  have w114902 := hC.w556807 L K ((2 : ℤ) • X.K + E) (by rw [w795580]; omega)
  rw [w795580] at w114902
  have hfr : (finrank L (X.R 2 E) : ℤ) = 2 * (w236986 L K : ℤ) - 2 + d + 1 - w236986 L K := w114902
  refine ⟨⟨hP.pos, hP.prim, hC.w581873 L K _, w428092, fun v _ => ?_⟩, ?_, ?_, ?_⟩
  · rw [w683248, hP.pow, hp1, Module.End.one_apply]
  · have := hP.deg
    omega
  · rw [w795580]
    have := hP.deg
    omega
  · intro j hj
    obtain ⟨v, w573381, w961853⟩ : ∃ v ∈ X.R 2 E ⊓ (pull X φ).eigenspace (ζ ^ j), v ≠ 0 := by
      apply Submodule.exists_mem_ne_zero_of_ne_bot
      intro hb
      apply hj
      unfold v490912
      rw [hb]
      simp
    have w000881 : pull X φ v = ζ ^ j • v := Module.End.mem_eigenspace_iff.1 (Submodule.mem_inf.1 w573381).2
    have w462571 : ∀ n : ℕ, (pull X φ ^ n) v = (ζ ^ j) ^ n • v := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, Module.End.mul_apply, w000881, map_smul, ih, smul_smul, ← pow_succ']
    have h1 := w462571 (orderOf φ)
    rw [w683248, pow_orderOf_eq_one, hp1, Module.End.one_apply] at h1
    have h3 : (ζ ^ j) ^ orderOf φ = 1 := by
      by_contra w713276
      apply w961853
      have h4 : ((ζ ^ j) ^ orderOf φ - 1) • v = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
      exact (smul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 w713276)
    rw [← pow_mul] at h3
    exact (hP.prim.pow_eq_one_iff_dvd _).1 h3

end w439130.w902588.w526801
