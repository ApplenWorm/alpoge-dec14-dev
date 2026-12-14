module
public import P.M51912

@[expose] public section

namespace w439130.V.w618655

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

private theorem w297295 {B w949398 : ℕ → ℕ} (hB : Computable B) (hs : Computable w949398) :
    Computable (w347205 B w949398) := by
  have add : ∀ c, Computable fun k : ℕ => k + c := fun c =>
    Primrec.nat_add.to_comp.comp Computable.id (Computable.const c)
  have term : Computable fun j => (B (w949398 j) + 1) * (w949398 j + 1) :=
    Primrec.nat_mul.to_comp.comp ((add 1).comp (hB.comp hs)) ((add 1).comp hs)
  have pow : Computable₂ fun a b : ℕ => a ^ b := (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  exact Primrec.nat_add.to_comp.comp (pow.comp (add 2) (add 2))
    ((w988441 term).comp (add 1))

private theorem w478704 (w513829 : w011933) {G : ℕ → ℕ} (hG : Computable G) :
    ∀ n, Computable (w126701^[n] G)
  | 0 => hG
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact w513829 _ (w478704 w513829 hG n)

theorem w290068 : w881497 := by
  intro w513829 B w949398 hB hs w264725
  have he : Computable (w235124 B w949398) :=
    w478704 w513829 (w297295 hB hs) 7
  exact ⟨he, w235124 B w949398, w300917 (w235124 B w949398), he, he.comp Primrec.nat_add.to_comp,
    w264725.2.1⟩

end w439130.V.w618655
