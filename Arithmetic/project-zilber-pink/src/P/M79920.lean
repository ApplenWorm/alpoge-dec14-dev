module
public import P.M04735
public import P.M74183
public import P.M17797

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
namespace w883580
open w357961 w357961.w080701 w357961.w080701.w063112

def w143041 (p : ℕ) [NeZero p] : ZMod (p ^ 1) ≃ ZMod p where
  toFun := w117678 p 0
  invFun y := (y.val : ZMod (p ^ 1))
  left_inv x := by
    have hx : x.val < p := by simpa using ZMod.val_lt x
    show (((w117678 p 0 x).val : ℕ) : ZMod (p ^ 1)) = x
    rw [show w117678 p 0 x = (x.val : ZMod p) by simp [w117678], ZMod.val_natCast_of_lt hx, ZMod.natCast_zmod_val]
  right_inv y := by
    have hy : y.val < p ^ 1 := by simpa using ZMod.val_lt y
    show w117678 p 0 ((y.val : ZMod (p ^ 1))) = y
    rw [show w117678 p 0 ((y.val : ZMod (p ^ 1))) = (((y.val : ZMod (p ^ 1))).val : ZMod p) by simp [w117678],
      ZMod.val_natCast_of_lt hy, ZMod.natCast_zmod_val]

variable {p : ℕ} [NeZero p]

theorem w790421 (x : ZMod (p ^ 1)) : w117678 p 0 x = (x.cast : ZMod p) := by
  simp [w117678, ZMod.natCast_val]

theorem w389690 (a b : ZMod (p ^ 1)) (c : ℕ) :
    w117678 p 0 (a - (c : ZMod (p ^ 1)) * b) = w117678 p 0 a - (c : ZMod p) * w117678 p 0 b := by
  have hd : p ∣ p ^ 1 := by simp
  rw [w790421, w790421, w790421, ZMod.cast_sub hd, ZMod.cast_mul hd,
    ZMod.cast_natCast hd]

theorem w143573 {E : w131897 → ZMod (p ^ 1)} (h : w369767 E) : w369767 (w117678 p 0 ∘ E) :=
  w523873 h (w143041 p)

theorem w024589 {E E₀ : w131897 → ZMod (p ^ 1)} (h : w369767 (v908891 E E₀)) :
    w369767 (v908891 (w117678 p 0 ∘ E) (w117678 p 0 ∘ E₀)) :=
  w523873 h ((w143041 p).prodCongr (w143041 p))

private def w005858 (c : ZMod p) : ZMod p × ZMod p ≃ ZMod p × ZMod p where
  toFun x := (x.1 - c * x.2, x.2)
  invFun x := (x.1 + c * x.2, x.2)
  left_inv x := by simp
  right_inv x := by simp

theorem w440379 {a b : w131897 → ZMod p} (h : w369767 (v908891 a b)) (c : ZMod p) :
    w369767 (v908891 (fun ω => a ω - c * b ω) b) :=
  w523873 h (w005858 c)

end w883580
