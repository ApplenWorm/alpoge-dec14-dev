import P.M08194

namespace w439130.E.w541061.w727035
open w357961
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w756867)

theorem w734330 : w104676 := by
  intro T s m dp w ε L v x hx hw
  induction x with
  | atom a =>
    have h := L.w983705 v a hx.1 hx.2
    show -((3 * ((1 : ℕ) : ℝ) - 2) * ε) ≤ L.Ψ v (L.val a)
    push_cast
    linarith
  | sup x y ih ih' =>
    have hxy : x.v783589 (fun a => w588642.v364617 T m a ∧ w588642.v561655 T v a) ∧ y.v783589 (fun a => w588642.v364617 T m a ∧ w588642.v561655 T v a) := hx
    have hw' : w756867 x + w756867 y ≤ w := hw
    have w112801 : (w689164.inf x y).v783589 (w588642.v364617 T m) :=
      (⟨hxy.1.mono fun _ h => h.1, hxy.2.mono fun _ h => h.1⟩ :
        x.v783589 (w588642.v364617 T m) ∧ y.v783589 (w588642.v364617 T m))
    have ht : L.Ψ v (x.eval L.val ⊓ y.eval L.val) ≤ ε := L.top v (w689164.inf x y) w112801 hw'
    have hs := L.w853319 v x y
    have w152338 := L.w599941 x y
    have hx' := ih hxy.1 (by omega)
    have hy' := ih' hxy.2 (by omega)
    show -((3 * ((w756867 x + w756867 y : ℕ) : ℝ) - 2) * ε) ≤ L.Ψ v (x.eval L.val ⊔ y.eval L.val)
    push_cast
    linarith
  | inf x y ih ih' =>
    have hxy : x.v783589 (fun a => w588642.v364617 T m a ∧ w588642.v561655 T v a) ∧ y.v783589 (fun a => w588642.v364617 T m a ∧ w588642.v561655 T v a) := hx
    have hw' : w756867 x + w756867 y ≤ w := hw
    have w112801 : (w689164.sup x y).v783589 (w588642.v364617 T m) :=
      (⟨hxy.1.mono fun _ h => h.1, hxy.2.mono fun _ h => h.1⟩ :
        x.v783589 (w588642.v364617 T m) ∧ y.v783589 (w588642.v364617 T m))
    have ht : L.Ψ v (x.eval L.val ⊔ y.eval L.val) ≤ ε := L.top v (w689164.sup x y) w112801 hw'
    have hs := L.w853319 v x y
    have w152338 := L.w599941 x y
    have hx' := ih hxy.1 (by omega)
    have hy' := ih' hxy.2 (by omega)
    show -((3 * ((w756867 x + w756867 y : ℕ) : ℝ) - 2) * ε) ≤ L.Ψ v (x.eval L.val ⊓ y.eval L.val)
    push_cast
    linarith

theorem w810399 : w470454 := by
  intro hT T s m dp w ε L hε v x x' hx hx' hw
  have w112801 : ∀ y : w689164 (w588642 T), y.v783589 (fun a => w588642.v364617 T m a ∧ w588642.v561655 T v a) → y.v783589 (w588642.v364617 T m) :=
    fun y hy => hy.mono fun _ h => h.1
  have hsup : L.Ψ v (x.eval L.val ⊔ x'.eval L.val) ≤ ε :=
    L.top v (w689164.sup x x') (⟨w112801 x hx, w112801 x' hx'⟩ : x.v783589 (w588642.v364617 T m) ∧ x'.v783589 (w588642.v364617 T m)) hw
  have hinf : L.Ψ v (x.eval L.val ⊓ x'.eval L.val) ≤ ε :=
    L.top v (w689164.inf x x') (⟨w112801 x hx, w112801 x' hx'⟩ : x.v783589 (w588642.v364617 T m) ∧ x'.v783589 (w588642.v364617 T m)) hw
  have hs := L.w853319 v x x'
  have h1 := hT T s m dp w ε L v x hx (by omega)
  have h2 := hT T s m dp w ε L v x' hx' (by omega)
  have hcast : ((w756867 x : ℝ) + (w756867 x' : ℝ)) * ε ≤ (w : ℝ) * ε :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hw) hε
  nlinarith

end w439130.E.w541061.w727035
