import P.M42059
import P.M09240

namespace w439130.w611278

open w595962

private theorem w487408 : v298554 id 0 fun g : ℕ => g :=
  .v929462 .id fun _ => le_rfl

private theorem w065466 {c : ℕ} (hc : c ≤ 99) : v298554 id 1 fun g : ℕ => g + c :=
  w487408.add (.const hc)

private theorem w247898 {c : ℕ} (hc : c ≤ 99) : v298554 id 1 fun g : ℕ => c ^ g :=
  (v298554.const hc).pow w487408

private theorem w285568 : v298554 id 3 w493923 :=
  show v298554 id 3 fun g => 2 ^ (g + 4) * (g + 2).factorial from
    ((v298554.const (c := 2) (by decide)).pow (w065466 (by decide))).mul
      (w065466 (by decide)).v038148

private theorem w384847 : v298554 id 4 fun g => w100696 g 2 :=
  show v298554 id 4 fun g => (g + 1) * ((g + 1) * 2 ^ 2) ^ g from
    ((w065466 (by decide)).mono (by decide)).mul
      (((w065466 (by decide)).mul (.const (c := 2 ^ 2) (by decide))).pow
        (w487408.mono (by decide)))

private theorem w989375 : v298554 id 9 fun g => w748248 g 2 := by
  have e := w384847
  have p : v298554 id 5 fun g => (g + 2) ^ w100696 g 2 :=
    ((w065466 (by decide)).mono (by decide)).pow e
  have q : v298554 id 2 fun g : ℕ => 2 ^ g * 2 ^ g :=
    (w247898 (by decide)).mul (w247898 (by decide))
  change v298554 id 9 fun g => 2 ^ g * 2 ^ g * ((g + 2) ^ w100696 g 2 *
    ((g + 2) ^ w100696 g 2 + w100696 g 2)) + w100696 g 2
  exact ((q.mono (by decide)).mul ((p.mono (by decide)).mul (p.add (e.mono (by decide))))).add
    (e.mono (by decide))

private theorem w922870 : v298554 id 12 w586307 :=
  show v298554 id 12 fun g => 2 * ((4 ^ g + 1) * w748248 g 2).factorial from
    (v298554.const (by decide)).mul
      (((((w247898 (by decide)).add (.const (c := 1) (by decide))).mono (by decide)).mul
        w989375).v038148)

private theorem w104462 : v298554 id 13 w001898 :=
  show v298554 id 13 fun g => w493923 g * w586307 g from
    (w285568.mono (by decide)).mul w922870

theorem w602975 : w766873 := fun g =>
  (w104462.w704225 (by decide) g).trans (ack_mono_left _ (by decide))

end w439130.w611278
