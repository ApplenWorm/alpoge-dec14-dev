import P.M21782

namespace w439130.D

section
variable {α : Type} [Primcodable α]

theorem w164233 {a N d : α → ℕ} (ha : Computable a) (hN : Computable N) (hd : Computable d) :
    Computable fun x => w040448 (a x) (N x) (d x) := by
  have hN1 : Computable fun x => N x - 1 := Primrec.nat_sub.to_comp.comp hN (w004186 1)
  have hT : Computable fun x => w355979 (a x) (N x) := by
    unfold w355979
    exact w040872 (w040872 (w004186 8) ha) (v100079 hN (w004186 2))
  have w143865 : Computable fun x => v989661 (a x) (N x) := by
    unfold v989661
    exact w947723 (w040872 hT (w947723 (w040872 ha hN) (w004186 2))) (w040872 (w040872 (w004186 2) ha) hN1)
  have hP : Computable fun x => w117922 (a x) (N x) := by
    unfold w117922
    exact w947723 (w947723 w143865 (w040872 (w040872 (w004186 100) (v100079 ha (w004186 2))) (v100079 hN (w004186 4)))) (w004186 5)
  unfold w040448
  exact w040872 (w040872 (w004186 2) (w947723 hd (w004186 1))) hP

theorem w350442 {B w949398 : ℕ → ℕ} {w930378 : ℕ → ℕ → ℕ → ℕ} (hB : Computable B) (hO : Computable w949398)
    (w643909 : Computable (fun q : ℕ × ℕ × ℕ => w930378 q.1 q.2.1 q.2.2))
    {a N d : α → ℕ} (ha : Computable a) (hN : Computable N) (hd : Computable d) :
    Computable fun x => w272355 B w949398 w930378 (a x) (N x) (d x) := by
  have hs : Computable fun x => w949398 (w040448 (a x) (N x) (d x)) := hO.comp (w164233 ha hN hd)
  have hb : Computable fun x => B (w949398 (w040448 (a x) (N x) (d x))) := hB.comp hs
  have hc : Computable fun x => w930378 (a x) (N x) (d x) := w643909.comp (ha.pair (hN.pair hd))
  unfold w272355
  exact w040872 hc (w947723 (w947723 hb (w040872 (w947723 hb (w004186 1)) hs)) (w004186 1))

end

theorem w853485 : w476857 := fun _ _ _ hB hO w643909 =>
  w350442 hB hO w643909 Computable.fst (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)

end w439130.D
