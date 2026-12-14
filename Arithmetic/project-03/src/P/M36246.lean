module
public import P.M14810
public import P.M26812
public import Mathlib.LinearAlgebra.Matrix.Permutation

@[expose] public section

namespace w439130.w056416

open Matrix

private theorem w232048 {n : Type*} [Fintype n] (U : Matrix n n ℤ) (Y : Matrix n n ℝ) (i j : n) :
    w197299 U Y i j = ∑ l, (∑ k, (U k i : ℝ) * Y k l) * (U l j : ℝ) := by
  simp [w197299, mul_apply]

theorem w723835 {n : Type*} [Fintype n] [DecidableEq n] {Y : Matrix n n ℝ} (hY : Y.PosDef)
    {U : Matrix n n ℤ} (hU : IsUnit U.det) : (w197299 U Y).PosDef := by
  have w557112 : (U.map ((↑) : ℤ → ℝ)).det = (U.det : ℝ) :=
    (RingHom.map_det (Int.castRingHom ℝ) U).symm
  have w713276 : (U.map ((↑) : ℤ → ℝ)).det ≠ 0 := by
    rw [w557112]
    exact Int.cast_ne_zero.mpr hU.ne_zero
  unfold w439130.w056416.w197299
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hY.conjTranspose_mul_mul_same (mulVec_injective_of_det_ne_zero w713276)

private theorem w564342 {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℤ)
    (Y : Matrix n n ℝ) (a b : n) :
    w197299 (M * (Equiv.swap a b).permMatrix ℤ) Y a a = w197299 M Y b b := by
  rw [w570194, w232048]
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.swap_apply_eq_iff]

theorem w384510 {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ w652666 (w197299 U Y) := by
  induction g with
  | zero =>
    refine ⟨1, by simp, 1, fun _ => 1, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, ?_⟩
    ext i
    exact i.elim0
  | succ g ih =>
    obtain ⟨U₁, hU₁, w159613⟩ := w873477 hY 0
    have w019538 : (w197299 U₁ Y).PosDef := w723835 hY hU₁
    obtain ⟨W, hW, w361170⟩ := ih (v788828.w164241 w019538)
    have h0 : 0 < w197299 U₁ Y 0 0 := w019538.diag_pos
    obtain ⟨V, hV, -, w859829, w195677, w466264⟩ := w779125 w019538.isHermitian.isSymm h0 W hW
    have hUV : w197299 (U₁ * V) Y = w197299 V (w197299 U₁ Y) := w570194 _ _ _
    have w049951 : (w197299 V (w197299 U₁ Y)).PosDef := w723835 w019538 hV
    refine ⟨U₁ * V, by rw [det_mul]; exact hU₁.mul hV, ?_⟩
    rw [hUV]
    refine w652666.w046875 w049951.isHermitian.isSymm (w859829 ▸ h0) (w466264 ▸ w361170)
      (fun j => by rw [w859829]; exact w195677 j) ?_
    intro hg
    have hP : IsUnit (U₁ * V * (Equiv.swap (0 : Fin (g + 1)) (Fin.succ ⟨0, hg⟩)).permMatrix ℤ).det := by
      rw [det_mul, det_mul, det_permutation]
      exact (hU₁.mul hV).mul (Units.isUnit _)
    have hswap := w159613 _ hP
    rw [w564342, hUV] at hswap
    have hsym := w049951.isHermitian.isSymm.apply (0 : Fin (g + 1)) (Fin.succ ⟨0, hg⟩)
    have hr := w195677 ⟨0, hg⟩
    have hst : w164241 (w197299 V (w197299 U₁ Y)) ⟨0, hg⟩ ⟨0, hg⟩ =
        w197299 V (w197299 U₁ Y) (Fin.succ ⟨0, hg⟩) (Fin.succ ⟨0, hg⟩) -
          w197299 V (w197299 U₁ Y) (Fin.succ ⟨0, hg⟩) 0 * w197299 V (w197299 U₁ Y) 0 (Fin.succ ⟨0, hg⟩) /
            w197299 V (w197299 U₁ Y) 0 0 := rfl
    rw [hst, w859829]
    rw [hsym] at hst ⊢
    set a := w197299 U₁ Y 0 0
    set t := w197299 V (w197299 U₁ Y) 0 (Fin.succ ⟨0, hg⟩)
    obtain ⟨hr₁, hr₂⟩ := abs_le.mp hr
    have w654578 : t * t / a ≤ a / 4 := by
      rw [div_le_iff₀ h0]
      nlinarith
    linarith

end w439130.w056416
