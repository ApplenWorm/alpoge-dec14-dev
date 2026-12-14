import P.M66795

noncomputable section

namespace w403962.w300987
open w357961
open w357961.w560388 (w689164 w816080)
open w357961.w560388.w779380 (w756867)

variable {T : w439130.w673368} {s : w816080} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}

private theorem _root_.w357961.w560388.w689164.v783589.v124596 {v : Option T.V} {x : w689164 (w226221 T)}
    (hx : x.v783589 (fun a => w226221.v732368 T m a ∧ w226221.w229208 T v a)) :
    x.v783589 (w226221.v732368 T m) :=
  hx.mono fun _ h => h.1

theorem w175935.w108687 (L : w175935 T s m dp w ε) (v : Option T.V)
    (x : w689164 (w226221 T))
    (hx : x.v783589 (fun a => w226221.v732368 T m a ∧ w226221.w229208 T v a))
    (hw : w756867 x ≤ w) :
    -((3 * (w756867 x : ℝ) - 2) * ε) ≤ L.slope v (x.eval L.value) := by
  induction x with
  | atom a =>
    have := L.w526573 v a hx.1 hx.2
    simp only [w756867, w689164.eval, Nat.cast_one]
    linarith
  | sup x y ihx ihy =>
    obtain ⟨hx, hy⟩ := hx
    have hw' : w756867 x + w756867 y ≤ w := hw
    have := L.w161788 v (x ⊓ y) ⟨hx.v124596, hy.v124596⟩ hw'
    have := L.w573106 v x y
    have := L.w268067 x y
    have := ihx hx (by omega)
    have := ihy hy (by omega)
    simp only [w756867, w689164.eval, w689164.w148012] at *
    push_cast
    linarith
  | inf x y ihx ihy =>
    obtain ⟨hx, hy⟩ := hx
    have hw' : w756867 x + w756867 y ≤ w := hw
    have := L.w161788 v (x ⊔ y) ⟨hx.v124596, hy.v124596⟩ hw'
    have := L.w573106 v x y
    have := L.w268067 x y
    have := ihx hx (by omega)
    have := ihy hy (by omega)
    simp only [w756867, w689164.eval, w689164.w325544] at *
    push_cast
    linarith

theorem w175935.w953413 (L : w175935 T s m dp w ε) (hε : 0 ≤ ε) (v : Option T.V)
    (x x' : w689164 (w226221 T))
    (hx : x.v783589 (fun a => w226221.v732368 T m a ∧ w226221.w229208 T v a))
    (hx' : x'.v783589 (fun a => w226221.v732368 T m a ∧ w226221.w229208 T v a))
    (hw : w756867 x + w756867 x' ≤ w) :
    L.w351697 (x.eval L.value) (x'.eval L.value) ≤ 3 * w * ε := by
  have hsup := L.w161788 v (x ⊔ x') ⟨hx.v124596, hx'.v124596⟩ hw
  have hinf := L.w161788 v (x ⊓ x') ⟨hx.v124596, hx'.v124596⟩ hw
  have := L.w573106 v x x'
  have := L.w108687 v x hx (by omega)
  have := L.w108687 v x' hx' (by omega)
  have : ((w756867 x : ℝ) + w756867 x') * ε ≤ w * ε :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hw) hε
  simp only [w689164.w325544, w689164.w148012] at hsup hinf
  nlinarith

end w403962.w300987
