module

public import P.M67032

@[expose] public section

namespace w439130.V.w052580

private lemma w121273 (hc : w074463) (h : w394550) :
    Computable fun i => Nat.find (h i) := by
  refine (Partrec.rfind hc.to_comp.partrec₂).of_eq_tot fun i => ?_
  refine Nat.mem_rfind.2 ⟨?_, fun hm => ?_⟩
  · simpa using Nat.find_spec (h i)
  · simpa using Nat.find_min (h i) hm

private lemma w540486 (hc : w074463) (h : w394550) :
    Computable fun g : ℕ => ∑ i ∈ Finset.range g, Nat.find (h i) := by
  have w424931 : Computable₂ fun (_ : ℕ) (p : ℕ × ℕ) => p.2 + Nat.find (h p.1) :=
    (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      ((w121273 hc h).comp (Computable.fst.comp Computable.snd))).to₂
  refine (Computable.nat_rec Computable.id (Computable.const 0) w424931).of_eq fun g => ?_
  induction g with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

theorem w678168 : w733912 := fun hc h =>
  (w540486 hc h).comp Computable.succ |>.of_eq fun _ => rfl

end w439130.V.w052580
