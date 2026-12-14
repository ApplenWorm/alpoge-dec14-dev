import P.M42059
import P.M09240

namespace w439130.w611278

open _root_.w595962

private theorem w194410 :
    v298554 (fun p : ℕ × ℕ => p.1 + p.2) 9 fun p => w356859 p.1 p.2 := by
  have hx : v298554 (fun p : ℕ × ℕ => p.1 + p.2) 0 fun p => p.1 := .v929462 .fst fun _ => le_self_add
  have hy : v298554 (fun p : ℕ × ℕ => p.1 + p.2) 0 fun p => p.2 := .v929462 .snd fun _ => le_add_self
  have g1 := hx.add (.const (c := 1) (by decide))
  have w066881 := hy.pow (.const (c := 2) (by decide))
  have a := g1.mul w066881
  have w412269 := a.pow (hx.mono (by decide))
  have b := (g1.mono (by decide)).mul w412269
  have n := (hy.mono (by decide)).mul b
  have tg := (v298554.const (c := 2) (by decide)).mul hx
  have w523290 := (hy.mono (by decide)).pow tg
  have w570428 := n.pow (.const (c := 2) (by decide))
  have d := (v298554.const (c := 2) (by decide)).mul w570428
  have e := (v298554.const (c := 4) (by decide)).pow (n.pow (tg.mono (by decide)))
  have f := d.mul (e.mono (by decide))
  have k := w412269.pow (w523290.mono (by decide))
  exact f.mul (k.mono (by decide))

theorem w388133 : w643456 := fun g M =>
  (w194410.w704225 (by decide) (g, M)).trans (ack_mono_left _ (by decide))

end w439130.w611278
