module
public import P.M51912

@[expose] public section

noncomputable section
namespace w439130.V.w618655

namespace w881497

private theorem w471187 (h : ℕ → ℕ) (k : ℕ) :
    ∑ j ∈ Finset.range k, h j = Nat.rec (motive := fun _ => ℕ) 0 (fun y IH => IH + h y) k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]

private theorem w540486 {h : ℕ → ℕ} (hh : Computable h) :
    Computable fun k => ∑ j ∈ Finset.range k, h j := by
  simp only [w471187]
  have w424931 : Computable₂ fun (_ : ℕ) (p : ℕ × ℕ) => p.2 + h p.1 :=
    Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd) (hh.comp (Computable.fst.comp Computable.snd))
  exact Computable.nat_rec Computable.id (Computable.const 0) w424931

private theorem w297295 {B w949398 : ℕ → ℕ} (hB : Computable B) (hs : Computable w949398) :
    Computable (w347205 B w949398) := by
  have hp : Computable fun k : ℕ => (k + 2) ^ (k + 2) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 2))
      (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 2))
  have ht : Computable fun j => (B (w949398 j) + 1) * (w949398 j + 1) :=
    Primrec.nat_mul.to_comp.comp (Primrec.nat_add.to_comp.comp (hB.comp hs) (Computable.const 1))
      (Primrec.nat_add.to_comp.comp hs (Computable.const 1))
  exact Primrec.nat_add.to_comp.comp hp
    ((w540486 ht).comp (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 1)))

private theorem w726273 (hj : w011933) {G : ℕ → ℕ} (hG : Computable G) (n : ℕ) :
    Computable (w126701^[n] G) := by
  induction n with
  | zero => exact hG
  | succ n ih => rw [Function.iterate_succ_apply']; exact hj _ ih

end w881497

open w881497 in
theorem w290068 : w881497 := by
  intro hj B w949398 hB hs w264725
  have w573381 : Computable (w235124 B w949398) := w726273 hj (w297295 hB hs) 7
  exact ⟨w573381, w235124 B w949398, w300917 (w235124 B w949398), w573381,
    w573381.comp₂ Primrec.nat_add.to_comp, w264725.2.1⟩

end w439130.V.w618655
