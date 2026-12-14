module
public import P.M25399
public import P.M87114

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606

section Constants
variable {α : Type} [Primcodable α] {N q d t u : α → ℕ}

private theorem w299154 (hd : Computable d) : Computable fun a => w087953 (d a) :=
  (w040872 (w004186 16) (v100079 (w947723 hd (w004186 1)) (w004186 2))).of_eq fun _ => rfl

private theorem w508241 (hN : Computable N) (hd : Computable d) :
    Computable fun a => w326709 (N a) (d a) :=
  have w110546 := w947723 hd (w004186 1)
  (w947723 (w947723 (w947723 (w947723 (w947723 (w040872 (w004186 16) (v100079 w110546 (w004186 2))) (w040872 w110546 (v100079 hN (w004186 2))))
    (w040872 w110546 hN)) (w040872 (w004186 2) hN)) hd) (w004186 3)).of_eq fun _ => rfl

private theorem w935482 (hN : Computable N) (hq : Computable q) (hd : Computable d)
    (ht : Computable t) : Computable fun a => w465163 (N a) (q a) (d a) (t a) (u a) :=
  (w040872 (w040872 (w040872 (w004186 8) (w947723 hN (w004186 1))) (w947723 (w475384 hN hq hd ht) (w004186 1)))
    (w508241 hN hd)).of_eq fun _ => rfl

private theorem w758571 (hN : Computable N) (hq : Computable q) (hd : Computable d)
    (ht : Computable t) : Computable fun a => w248940 (N a) (q a) (d a) (t a) (u a) :=
  have hn := w027230 hN hq ht
  have hg := w736593 hN hq ht
  have hr := w908738 hN ht
  (w947723 (w947723 (w040872 (w299154 hd)
    (w947723 (w947723 (w947723 (w947723 (w947723 (w947723 (w004186 2) (w040872 hn hd)) (w040872 (w040872 (w947723 hd (w004186 2)) hg) hn))
      (w040872 (w040872 hg hn) hd)) hn) (w040872 (w040872 hr hn) hd)) (w040872 hr hd))) hN) (w004186 1)).of_eq fun _ => rfl

private theorem w094144 (hN : Computable N) (hd : Computable d) (hu : Computable u) :
    Computable fun a => w435140 (N a) (q a) (d a) (t a) (u a) :=
  (w947723 (w040872 (w004186 2) (w970657 hN))
    (w040872 (w040872 (w040872 (w004186 64) (v100079 (w947723 hd (w004186 1)) (w004186 3))) (w947723 hu (w004186 1))) hN)).of_eq
    fun _ => rfl

end Constants

theorem w957811 : w666218 := by
  have hN : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hq : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have hd : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have ht : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hu : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  exact (w040872 (w947723 (w947723 (w947723 (w947723 (w736593 hN hq ht) (w908738 hN ht))
      (w040872 (w475384 hN hq hd ht) hd)) hd) (w004186 4))
    (w947723 (w947723 (w947723 (w935482 (u := fun p => p.2.2.2.2) hN hq hd ht)
      (w758571 (u := fun p => p.2.2.2.2) hN hq hd ht))
      (w094144 (q := fun p => p.2.1) (t := fun p => p.2.2.2.1) hN hd hu)) (w004186 1))).of_eq
    fun _ => rfl

end w439130.v447140.v804606
