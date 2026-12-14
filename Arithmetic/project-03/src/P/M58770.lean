module
public import P.M41319
public import P.M64500

@[expose] public section

noncomputable section
namespace w439130.v447140

theorem w350172 {α : Type} [Primcodable α] {n d t : α → ℕ} (hn : Computable n)
    (hd : Computable d) (ht : Computable t) : Computable fun a => w117626 (n a) (d a) (t a) := by
  have hr : Computable fun a => w298934 (n a) (d a) (t a) :=
    w040872 (w040872 (w040872 (w004186 2) hn) (w947723 hd (w004186 1))) (w947723 ht (w004186 1))
  have hν : Computable fun a => w772693 (d a) (t a) :=
    w040872 (w947723 (w040872 (w004186 3) hd) (w004186 4)) (w947723 ht (w004186 1))
  have w367731 : Computable fun a => w298934 (n a) (d a) (t a) ^ 2 := v100079 hr (w004186 2)
  exact w947723 (w947723 (w040872 (w947723 w367731 (w004186 1))
      (w947723 (w947723 (w382809 hn hd ht)
        (v100079 (w947723 (w947723 hd (w040872 (w004186 2) hν)) (w004186 2)) (w004186 8))) (w004186 1)))
    (w040872 (w004186 2) w367731)) (w004186 7)

theorem w422471 {α : Type} [Primcodable α] {B : ℕ → ℕ} (w010438 : Computable B)
    {n d t : α → ℕ} (hn : Computable n) (hd : Computable d) (ht : Computable t) :
    Computable fun a => w617737 B (n a) (d a) (t a) := by
  have hk := w350172 hn hd ht
  have hB : Computable fun a => B (w117626 (n a) (d a) (t a)) := w010438.comp hk
  have hL : Computable fun a =>
      w283155 (B (w117626 (n a) (d a) (t a))) (B (w117626 (n a) (d a) (t a)))
        (w117626 (n a) (d a) (t a)) :=
    w040872 (w947723 (w947723 hB hB) (w004186 1)) (v100079 (w947723 hk (w004186 1)) (w004186 2))
  exact w040872 (w947723 hL (w004186 1)) (v100079 (w947723 hd (w004186 2)) (w004186 2))

theorem w859151 : w916111 := by
  intro B w010438
  have h1 : Computable fun a : ℕ × ℕ × ℕ => a.1 := Computable.fst
  have h2 : Computable fun a : ℕ × ℕ × ℕ => a.2.1 := Computable.fst.comp Computable.snd
  have h3 : Computable fun a : ℕ × ℕ × ℕ => a.2.2 := Computable.snd.comp Computable.snd
  refine ⟨w422471 w010438 h1 h2 h3, ?_⟩
  have hd : Computable fun a : ℕ × ℕ => a.1 := Computable.fst
  have ht : Computable fun a : ℕ × ℕ => a.2 := Computable.snd
  have w469865 : Computable fun a : ℕ × ℕ => a.1 + 2 := w947723 hd (w004186 2)
  have hN : Computable fun a : ℕ × ℕ => w591814 (a.1 + 2) a.2 :=
    w947723 (w040872 (w040872 (w004186 12) (w947723 (w553206.to_comp.comp w469865) (w004186 1)))
      (v100079 (w947723 ht (w004186 1)) (w004186 2))) (w004186 2)
  have hT : Computable fun a : ℕ × ℕ => w149115 a.2 := w947723 (w040872 (w004186 12) ht) (w004186 11)
  exact w947723 (w040872 (w947723 hd (w004186 6)) (w947723 (w422471 w010438 hN w469865 hT)
      (w040872 (w040872 (w004186 8) (w947723 hd (w004186 4))) (w947723 ht (w004186 1)))))
    (w040872 (w040872 (w004186 6) (w947723 ht (w004186 1))) hN)

end w439130.v447140
