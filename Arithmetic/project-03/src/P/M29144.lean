module
public import P.M22588
public import P.M41312

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606

theorem w908582 (F : ℕ → ℕ) (m : ℕ) :
    (Finset.range m).sup F = Nat.rec (motive := fun _ => ℕ) 0 (fun k x => max (F k) x) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.range_add_one, Finset.sup_insert, ih]

theorem w572761 {A : ℕ × ℕ × ℕ → ℕ} (hA : Computable A) :
    Computable fun p : ℕ × ℕ => w181555 (fun n d t => A (n, d, t)) p.1 p.2 := by
  have w424931 : Computable fun x : (ℕ × ℕ) × ℕ × ℕ => max (A (x.2.1, x.1.2, 0)) x.2.2 :=
    Primrec.nat_max.to_comp.comp
      (hA.comp ((Computable.fst.comp Computable.snd).pair
        ((Computable.snd.comp Computable.fst).pair (w004186 0))))
      (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec (σ := ℕ) Computable.fst (w004186 0) w424931.to₂).of_eq fun p =>
    (w908582 (fun n => A (n, p.2, 0)) p.1).symm

theorem w064232 : w236272 := by
  intro A w809109 hA w916902
  have hn : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
  have he : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have hd : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
  have hc : Computable fun p : ℕ × ℕ × ℕ => w809109 p.2.2 := w916902.comp hd
  have hM : Computable fun p : ℕ × ℕ × ℕ => w181555 (fun n d t => A (n, d, t)) p.1 p.2.2 :=
    ((w572761 hA).comp (hn.pair hd)).of_eq fun _ => rfl
  have hq : Computable fun p : ℕ × ℕ × ℕ => 2 * (p.1 ^ 2 + 2) :=
    w040872 (w004186 2) (w947723 (v100079 hn (w004186 2)) (w004186 2))
  have hE : Computable fun p : ℕ × ℕ × ℕ =>
      2 * w809109 p.2.2 * (2 * (p.1 ^ 2 + 2) * (p.1 + 1 + p.1 * p.2.1) + w181555 (fun n d t => A (n, d, t)) p.1 p.2.2) +
        (w809109 p.2.2 * (2 * (p.1 ^ 2 + 2) * p.1 * p.2.1)) ^ 2 :=
    w947723 (w040872 (w040872 (w004186 2) hc) (w947723 (w040872 hq (w947723 (w947723 hn (w004186 1)) (w040872 hn he))) hM))
      (v100079 (w040872 hc (w040872 (w040872 hq hn) he)) (w004186 2))
  exact hE.of_eq fun p => by rw [w710467]

end w439130.v447140.v804606
