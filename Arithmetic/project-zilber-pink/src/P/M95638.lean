module
public import P.M98009
public import P.M99538
public import P.M43883
public import P.M09124
public import P.M92068
public import P.M25480

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal
noncomputable section
namespace w883580
open w357961 w357961.w080701

variable {p : ℕ} [Fact p.Prime]

theorem w556888 (v : ZMod p) :
    v489398 p (Function.Embedding.refl ℕ) (e p 0 + v • e p 1) = fun ω => v724479 p 0 ω + v * v724479 p 1 ω := by
  rw [w964112, w246463]
  simp only [e, w037283]
  rfl

theorem w888454 (v : ZMod p) : (e p 0 + v • e p 1 : v954643 p) ≠ 0 := by
  intro h
  have := congrArg (fun f : v954643 p => f 0) h
  simp [e] at this

theorem w418397 (v : ZMod p) : w369767 fun ω => v724479 p 0 ω + v * v724479 p 1 ω := by
  rw [← w556888]
  exact w191077.w651216 (w888454 v)

theorem w822444 : w369767 (v908891 (v724479 p 0) (v724479 p 1)) := by
  have h := w191077.w291054 (p := p) (ι := Function.Embedding.refl ℕ) w191077.w103506
  simpa only [e, w037283, Function.Embedding.refl_apply] using h

theorem w773173 {W : w630197 p} [W.IsDense] (D : v873289 W) {γ : ℝ → ℝ≥0} (hγ : w485894 p γ) (v : ZMod p) :
    w714229.v957874 (D.B (Function.Embedding.refl ℕ)) γ (v : OnePoint (ZMod p)) =
      D.w173384 γ fun ω => v724479 p 0 ω + v * v724479 p 1 ω := by
  show (D.B (Function.Embedding.refl ℕ)).F γ (e p 0 + v • e p 1) = _
  rw [D.link _ γ _ hγ (w888454 v), w556888]

end w883580
