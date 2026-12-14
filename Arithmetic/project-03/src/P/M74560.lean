module
public import P.M22588
public import P.M41312

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606

theorem w788671 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (d t m : ℕ) : w524820 A (m + 1) d t =
    Nat.rec (motive := fun _ => ℕ) d
      (fun k x => max (d * (k + 3 + A (k + 2) (k + 3) d t)) (x * (2 + A (k + 2) (k + 3) d t))) m := by
  induction m with
  | zero => exact (by rw [w524820] : w524820 A 1 d t = d)
  | succ m ih => rw [w524820, ih]

theorem w267282 : w574903 := by
  intro A hA
  have hm : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hd : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have ht : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
  have w424931 : Computable fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ × ℕ =>
      max (x.1.1.2.1 * (x.2.1 + 3 + A (x.2.1 + 2, x.2.1 + 3, x.1.1.2.1, x.1.1.2.2)))
        (x.2.2 * (2 + A (x.2.1 + 2, x.2.1 + 3, x.1.1.2.1, x.1.1.2.2))) := by
    have f1 : Computable fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ × ℕ => x.1.1 := Computable.fst.comp Computable.fst
    have k : Computable fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ × ℕ => x.2.1 := Computable.fst.comp Computable.snd
    have e : Computable fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ × ℕ => x.2.2 := Computable.snd.comp Computable.snd
    have w573381 : Computable fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ × ℕ =>
        A (x.2.1 + 2, x.2.1 + 3, x.1.1.2.1, x.1.1.2.2) :=
      hA.comp ((w947723 k (w004186 2)).pair ((w947723 k (w004186 3)).pair ((hd.comp f1).pair (ht.comp f1))))
    exact Primrec.nat_max.to_comp.comp (w040872 (hd.comp f1) (w947723 (w947723 k (w004186 3)) w573381))
      (w040872 e (w947723 (w004186 2) w573381))
  have hrec := Computable.nat_rec (σ := ℕ) Computable.snd (hd.comp Computable.fst) w424931.to₂
  refine (Computable.nat_casesOn hm (w004186 0) hrec.to₂).of_eq fun p => ?_
  obtain ⟨n, d, t⟩ := p
  cases n with
  | zero => exact (by rw [w524820] : w524820 (fun n R d t => A (n, R, d, t)) 0 d t = 0).symm
  | succ m => exact (w788671 (fun n R d t => A (n, R, d, t)) d t m).symm

end w439130.v447140.v804606
