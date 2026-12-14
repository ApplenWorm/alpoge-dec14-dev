module
public import P.M65462

@[expose] public section

namespace w439130.w409989.w451509

namespace w698683

private theorem w359372 {α : Type*} [Primcodable α] {f g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec (fun x => f x + g x) :=
  Primrec.nat_add.comp hf hg

private theorem w526946 {α : Type*} [Primcodable α] {f g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec (fun x => f x * g x) :=
  Primrec.nat_mul.comp hf hg

private theorem w133508 {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    Primrec (fun x => f x ^ 3) :=
  (w526946 (w526946 hf hf) hf).of_eq fun x => by ring

private theorem w570180 {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    Primrec (fun x => f x ^ 2) :=
  (w526946 hf hf).of_eq fun x => by ring

private theorem w855008 {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    Primrec (fun x => f x + 1) :=
  w359372 hf (Primrec.const 1)

end w698683

open w698683 in
theorem w798834 : w698683 := by
  refine ⟨?_, ?_⟩
  · have w623877 : Primrec (fun p : ℕ × ℕ => p.1) := Primrec.fst
    have w522194 : Primrec (fun p : ℕ × ℕ => p.2) := Primrec.snd
    exact w359372 (w855008 w522194)
      (w526946 (Primrec.const 2400)
        (w570180 (w526946 (w855008 w623877) (w133508 w522194))))
  · have w623877 : Primrec (fun p : ℕ × ℕ × ℕ => p.1) := Primrec.fst
    have hbase : Primrec (fun p : ℕ × ℕ × ℕ => p.2.1) := Primrec.fst.comp Primrec.snd
    have hshift : Primrec (fun p : ℕ × ℕ × ℕ => p.2.2) := Primrec.snd.comp Primrec.snd
    exact w359372 hshift
      (w526946 (Primrec.const 2)
        (w526946 (w526946 (w855008 w623877) (w133508 hshift))
          (w570180 hbase)))

end w439130.w409989.w451509
