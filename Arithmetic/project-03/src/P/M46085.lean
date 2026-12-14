module
public import P.M22588
public import P.M41312

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606

section Choose
variable {α : Type} [Primcodable α]

private theorem w769821 {f : α → ℕ} (hf : Computable f) :
    Computable fun a => (f a).choose 2 :=
  (v852821 (w040872 hf (v425271 hf (w004186 1))) (w004186 2)).of_eq fun a => (Nat.choose_two_right (f a)).symm

end Choose

theorem w683116 : w549196 := by
  intro A hA
  have hn : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hd : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have ht : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
  have w573381 : Computable fun p : ℕ × ℕ × ℕ => A (p.1 + 1, p.1 + 1, p.2.1, 2 * p.2.2 + 1) :=
    hA.comp ((w947723 hn (w004186 1)).pair ((w947723 hn (w004186 1)).pair (hd.pair (w947723 (w040872 (w004186 2) ht) (w004186 1)))))
  exact (w947723 (w947723 (w004186 1) hd) (w040872 (w040872 hn hd) (w947723 (w947723 (w004186 3) hd)
    (w947723 (w947723 (w947723 hn (w004186 1)) w573381) (w040872 hd (w947723 (w947723 hn (w004186 2)) w573381)))))).of_eq fun _ => rfl

theorem w108950 : w736544 := by
  intro A hA
  have hk : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hd : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have ht : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
  have w573381 : Computable fun p : ℕ × ℕ × ℕ => A (p.1 + 1, p.2.1, p.2.2) :=
    hA.comp ((w947723 hk (w004186 1)).pair (hd.pair ht))
  exact (w947723 (w947723 (w947723 (w040872 w573381 (w947723 hk (w004186 1))) (w040872 hk hd))
    (w040872 (w040872 (w004186 2) hk) (w947723 hk (w004186 2)))) (w004186 1)).of_eq fun _ => rfl

theorem w552131 : w701406 := by
  intro A hA
  have hn : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hd : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have ht : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
  have w573381 : Computable fun p : ℕ × ℕ × ℕ => A (p.1, p.2.1, (p.2.2 + 1) * (p.1.choose 2 + 1)) :=
    hA.comp (hn.pair (hd.pair (w040872 (w947723 ht (w004186 1)) (w947723 (w769821 hn) (w004186 1)))))
  exact (w947723 w573381 (w040872 (w040872 (w004186 2) hn) hn)).of_eq fun _ => rfl

theorem w652888 : w579178 := by
  intro A hA
  refine ⟨?_, ?_⟩
  · have hn : Computable fun p : ℕ × ℕ => p.1 := Computable.fst
    have hd : Computable fun p : ℕ × ℕ => p.2 := Computable.snd
    have w573381 : Computable fun p : ℕ × ℕ => A (p.1, p.2, 0) := hA.comp (hn.pair (hd.pair (w004186 0)))
    exact (w947723 (w947723 (w947723 w573381 (w040872 (w947723 (w769821 hn) (w004186 1))
      (w947723 (w040872 (w004186 2) hn) (w004186 1)))) hn) (w004186 1)).of_eq fun _ => rfl
  · have w573381 : Computable fun n : ℕ => A (n, 1, 0) := hA.comp (Computable.id.pair ((w004186 1).pair (w004186 0)))
    exact (w947723 (w947723 (w040872 (w004186 2) w573381) (w769821 Computable.id)) (w004186 1)).of_eq fun _ => rfl

end w439130.v447140.v804606
