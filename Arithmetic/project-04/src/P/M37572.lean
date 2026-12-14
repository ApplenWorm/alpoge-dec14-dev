import P.M79687
import P.M19983

namespace w439130.E.v798222
open w439130 w439130.v896959

theorem w391620 : w704038 := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem w179588 : w605462 := fun _ _ _ _ hf hg =>
  ⟨w947723 hf hg, w040872 hf hg, v100079 hf hg, Primrec.nat_max.to_comp.comp hf hg, Primrec.nat_sub.to_comp.comp hf hg⟩

theorem w229294 : w964004 := by
  intro α _ f m n hf hm hn
  have key : ∀ (k a : ℕ), Nat.rec (motive := fun _ => ℕ) a (fun _ IH => f IH) k = f^[k] a := by
    intro k a
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ← ih]
  exact (Computable.nat_rec (h := fun _ p => f p.2) hm hn
    (hf.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun x => key _ _

theorem w642975 : w216963 := by
  have key : ∀ m n : ℕ, (fun y => 2 ^ y)^[m] n = w719260 m n := by
    intro m n
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih]; rfl
  exact (w229294 (ℕ × ℕ) (fun y => 2 ^ y) Prod.fst Prod.snd (v100079 (w004186 2) Computable.id) Computable.fst
    Computable.snd).of_eq fun p => key _ _

end w439130.E.v798222
