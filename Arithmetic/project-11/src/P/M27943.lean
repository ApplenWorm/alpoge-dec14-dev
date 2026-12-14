import P.M81657
import P.M19983
import P.M37572
import P.M69720
import P.M68965

namespace w403962.w897473

open w439130 w439130.D w439130.E

section
variable {α : Type} [Primcodable α]

private theorem w149688 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun x => f x - g x :=
  Primrec.nat_sub.to_comp.comp hf hg

private theorem w612418 {a N : α → ℕ} (ha : Computable a)
    (hN : Computable N) : Computable fun x => w687239 (a x) (N x) :=
  w947723 (w040872 (w040872 (w040872 (w004186 8) ha) (v100079 hN (w004186 2))) (w947723 (w040872 ha hN) (w004186 2)))
    (w040872 (w040872 (w004186 2) ha) (w149688 hN (w004186 1)))

theorem w208095 {a N d : α → ℕ} (ha : Computable a) (hN : Computable N)
    (hd : Computable d) :
    Computable fun x => w231904 (a x) (N x) (d x) :=
  w040872 (w040872 (w004186 2) (w947723 hd (w004186 1))) (w947723 (w947723 (w612418 ha hN)
    (w040872 (w040872 (w004186 100) (v100079 ha (w004186 2))) (v100079 hN (w004186 4)))) (w004186 5))

theorem w939723 {B w949398 : ℕ → ℕ} {w930378 : ℕ → ℕ → ℕ → ℕ}
    (hB : Computable B) (hO : Computable w949398)
    (w643909 : Computable (fun q : ℕ × ℕ × ℕ => w930378 q.1 q.2.1 q.2.2))
    {a N d : α → ℕ} (ha : Computable a) (hN : Computable N) (hd : Computable d) :
    Computable fun x => w574851 B w949398 w930378 (a x) (N x) (d x) := by
  have hs : Computable fun x => w949398 (w231904 (a x) (N x) (d x)) :=
    hO.comp (w208095 ha hN hd)
  have hb := hB.comp hs
  exact w040872 (w643909.comp (ha.pair (hN.pair hd)))
    (w947723 (w947723 hb (w040872 (w947723 hb (w004186 1)) hs)) (w004186 1))

private theorem w417665 {a N d : α → ℕ} (ha : Computable a)
    (hN : Computable N) :
    Computable fun x => w579948 (a x) (N x) (d x) :=
  w040872 (w040872 (w004186 2) (v100079 (w947723 hN (w004186 1)) (w004186 2))) (w947723 (w947723 (w040872 ha hN) hN) (w004186 1))

private theorem w717120 {a N d : α → ℕ} (ha : Computable a) (hN : Computable N)
    (hd : Computable d) :
    Computable fun x => w943011 (a x) (N x) (d x) :=
  w947723 hd (w040872 hN (w040872 ha (w149688 hN (w004186 1))))

private theorem w773867 {a N d : α → ℕ} (ha : Computable a) (hN : Computable N)
    (hd : Computable d) :
    Computable fun x => w639024 (a x) (N x) (d x) :=
  w040872 (w947723 (w040872 ha hN) (w004186 2)) (w947723 (w947723 (w717120 ha hN hd) hd) (w004186 2))

private theorem w912996 {a N : α → ℕ} (ha : Computable a)
    (hN : Computable N) :
    Computable fun x => w722248 (a x) (N x) :=
  w947723 (w040872 hN (w149688 (w040872 ha hN) (w004186 1)))
    (w040872 hN (w040872 ha (w149688 hN (w004186 1))))

private theorem w496402 {a N d : α → ℕ} (ha : Computable a) (hN : Computable N)
    (hd : Computable d) :
    Computable fun x => w450743 (a x) (N x) (d x) := by
  have hS : Computable fun x => w392837 (a x) (N x) :=
    w040872 (w040872 (w004186 64) (v100079 (w947723 hN (w004186 1)) (w004186 6)))
      (v100079 (w947723 (w040872 ha hN) (w004186 1)) (w004186 4))
  have hcols (k : ℕ) : Computable fun x => (k * N x + 1) * (k * a x * N x + 1) :=
    w040872 (w947723 (w040872 (w004186 k) hN) (w004186 1)) (w947723 (w040872 (w040872 (w004186 k) ha) hN) (w004186 1))
  have hN1 : Computable fun x => (N x - 1 + 1) * (a x * N x + 1) :=
    w040872 (w947723 (w149688 hN (w004186 1)) (w004186 1)) (w947723 (w040872 ha hN) (w004186 1))
  have hR : Computable fun x => w051126 (a x) (N x) := w947723 hN1 (hcols 2)
  have hY : Computable fun x => w896441 (a x) (N x) := w947723 hN1 hN1
  exact w947723 (w040872 (w040872 hd (w947723 (hcols 3) hR)) (w947723 (w947723 (w947723 hS (hcols 3)) hR) (w004186 3)))
    (w040872 (w040872 hd (w947723 (hcols 2) hY)) (w947723 (w947723 (w947723 hS (hcols 2)) hY) (w004186 3)))

end

private theorem w241319 : Computable (fun q : ℕ × ℕ × ℕ => q.1) ∧
    Computable (fun q : ℕ × ℕ × ℕ => q.2.1) ∧
    Computable (fun q : ℕ × ℕ × ℕ => q.2.2) :=
  ⟨.fst, .comp .fst .snd, .comp .snd .snd⟩

theorem w144059 : Computable w658245 :=
  w612099.to_comp

theorem w689344 (w729349 : ℕ → ℕ → ℕ → ℕ)
    (w173639 : Computable fun q : ℕ × ℕ × ℕ => w729349 q.1 q.2.1 q.2.2) :
    Computable fun q : ℕ × ℕ × ℕ => w562881 w729349 q.1 q.2.1 q.2.2 := by
  obtain ⟨ha, hN, hd⟩ := w241319
  have hr := w417665 (d := fun q : ℕ × ℕ × ℕ => q.2.2) ha hN
  have hm : Computable fun q : ℕ × ℕ × ℕ => w998672 w579948 q.1 q.2.1 q.2.2 :=
    w947723 (w947723 (w947723 (w040872 hr (w947723 (w947723 (w004186 1) hN) (w773867 ha hN hd))) (w004186 1))
      (w717120 ha hN hd)) (w773867 ha hN hd)
  have hs := w912996 ha hN
  have hg : Computable fun q : ℕ × ℕ × ℕ => w713290 w579948 q.1 q.2.1 q.2.2 :=
    w040872 (w040872 hd (w947723 (w040872 (w004186 2) hs) (w004186 2)))
      (w947723 (w947723 (w040872 hr (w947723 (w947723 (w947723 (w040872 ha hN) hN) ha) (w004186 6))) (w040872 (w004186 2) hs))
        (w004186 3))
  have hp : Computable fun q : ℕ × ℕ × ℕ => w712640 w579948 q.1 q.2.1 q.2.2 :=
    w040872 hd (w947723 (w947723 (w004186 1) (w040872 (w004186 4) (w040872 hN (w040872 ha (w149688 hN (w004186 1))))))
      (w040872 (w004186 2) (w040872 hr (w947723 hN (w004186 1)))))
  exact w040872 (w040872 (w947723 (w947723 hm (w040872 w173639 (w947723 hm (w004186 1)))) (w004186 1))
      (w947723 (w947723 (w947723 hg (w496402 ha hN hd)) hp) (w004186 1)))
    (w947723 (w040872 (w004186 4) (w612418 ha hN)) (w004186 4))

theorem w236926 : w503365 := by
  obtain ⟨ha, hN, hd⟩ := w241319
  have w173639 : Computable fun q : ℕ × ℕ × ℕ => w322994 q.1 q.2.1 q.2.2 :=
    w040872 (w004186 100) (v100079 (w947723 (w947723 (w040872 ha hN) hd) (w004186 2)) (w004186 3))
  exact ⟨w161060, w939723 w144059
    (v798222.w175059 v798222.w391620 v798222.w179588) (w689344 _ w173639) ha hN hd,
    w155288⟩

end w403962.w897473
