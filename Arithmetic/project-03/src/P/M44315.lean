import P.M51912
import P.M37779
import P.M37572
import P.M69720

namespace w439130.w250134.w618655
open w439130.V.w618655

private theorem w988441 {f : ℕ → ℕ} (hf : Computable f) :
    Computable fun n => ∑ j ∈ Finset.range n, f j := by
  have h : Computable fun n : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun j s => s + f j) n :=
    Computable.nat_rec Computable.id (Computable.const 0) <|
      Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
        (hf.comp (Computable.fst.comp Computable.snd)) |>.to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]

theorem w297295 : Computable (w347205 E.w858269 w949398) := by
  have hB : Computable E.w858269 := E.v798222.w475435.2 _ _ E.w497490.w956071 E.v798222.w475435.1
  have hs : Computable w949398 := E.v798222.w175059 E.v798222.w391620 E.v798222.w179588
  have add : ∀ c, Computable fun k : ℕ => k + c := fun c =>
    Primrec.nat_add.to_comp.comp Computable.id (Computable.const c)
  have term : Computable fun j => (E.w858269 (w949398 j) + 1) * (w949398 j + 1) :=
    Primrec.nat_mul.to_comp.comp ((add 1).comp (hB.comp hs)) ((add 1).comp hs)
  have pow : Computable₂ fun a b : ℕ => a ^ b := (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  exact Primrec.nat_add.to_comp.comp (pow.comp (add 2) (add 2)) ((w988441 term).comp (add 1))

end w439130.w250134.w618655
