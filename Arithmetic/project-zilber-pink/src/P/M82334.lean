module
public import P.M04735
public import P.M03106

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

namespace w883580
open w357961 w357961.w080701

theorem w609959 {q : ℕ} [NeZero q] {X : w131897 → ZMod q} (hX : w369767 X) (d : ℕ) :
    H (fun ω => (X ω).val / d) ≤ Real.log q := by
  have hL : Loc X := hX.1
  have h1 : H (fun ω => (X ω).val / d) ≤ H X := w899499 hL (by intro ω ω' h; simp only [h])
  have h2 : H X ≤ Real.log (Fintype.card (ZMod q)) := w340130 hL
  rw [ZMod.card] at h2
  exact h1.trans h2

end w883580
