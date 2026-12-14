module

public import P.M21139
public import P.M27881
public import P.M65867
public import P.M21443
public import P.M13756
public import P.M94311

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w296662.w565755.v249888
open w357961 w357961.w075803 w903466 w920300.w296662
open w357961.w560388 (v645707 w623087 w169362)

namespace w791816

variable {p : ℕ} [Fact p.Prime]

theorem w008069 {σ : Type} [Fintype σ] [DecidableEq σ] (M : Matrix σ σ (v608917 p))
    (hM : IsUnit M.det) : w012146 M := by
  have unit : IsUnit (WittVector.constantCoeff.mapMatrix M) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
    exact hM.map _
  exact Matrix.linearIndependent_rows_of_isUnit unit

theorem w517104 (w188591 : w521680) {M : w322504.{0} (w080701.w702044 p)} {x y : M.F}
    (h : ∀ ε > 0, w623087 x y ε) : x = y := by
  have hx : w775657 p (fun _ => x) x := ⟨0, Eventually.of_forall fun _ => by
    simpa using w560388.w623087.v419109 x le_rfl⟩
  have hy : w775657 p (fun _ => x) y := ⟨1, Eventually.of_forall fun D =>
    h _ (by have : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D; positivity)⟩
  exact (w188591 p M (fun _ => x)).2.1 x y hx hy

end w791816

open w791816 in
theorem w441513 : w791816 := by
  intro w188591 p _ _ W n ζ ξ κ _ _ _ w693142 hT σ _ _ M a hM hbase A _ _ Z w w512847 hw
  obtain ⟨E, hE, w752278⟩ := hT (I := Bool) (τ := fun _ => σ) Z w (fun b => bif b then M else 1) (fun _ => a) w512847 hw
    (fun b => by cases b
                 · exact w008069 1 (by simp)
                 · exact w008069 M hM)
  have w118672 : ξ E M a = ξ E 1 a := (hbase E hE).trans (w693142.base E a hE).symm
  refine w517104 w188591 fun ε hε => ?_
  obtain ⟨Φ, Ψ, hΦ, hΨ, -, hi⟩ := w752278 (ε / 2) (half_pos hε)
  have top := hi true
  have bot := hi false
  simp only [Bool.cond_true, Bool.cond_false, Matrix.one_mul] at top bot
  rw [w118672] at top
  simpa using (top.symm.trans bot)

end w920300.w296662.w565755.v249888
