import P.M81853

noncomputable section

namespace w439130.w824234.w287546

open MvPolynomial V.w052580 V.w618655

theorem w839256 {α β : Type} [Primcodable α] [Primcodable β] {f : α → List β} {g : α → β → ℕ}
    (hf : Primrec f) (hg : Primrec₂ g) : Primrec fun a => ((f a).map (g a)).sum := by
  have hh : Primrec₂ fun (a : α) (p : β × ℕ) => g a p.1 + p.2 :=
    Primrec.nat_add.comp (hg.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  have h := Primrec.list_foldr hf (Primrec.const 0) hh
  refine h.of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons b l ih => simp [ih]

theorem w532994 : Primrec size :=
  w839256 Primrec.id
    (Primrec.succ.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)))

def w336478 (a : List ℕ × w838412) : ℕ :=
  a.2.2.1.length + a.2.2.2.2.1 + a.1.length + 1 + size a.2.1 + (a.2.2.2.1.map size).sum +
    (a.2.2.2.2.2.1.map fun u => size u.1 + size u.2).sum + a.1.length * a.2.2.2.2.1

theorem w127057 : Primrec w336478 := by
  have c1 : Primrec fun a : List ℕ × w838412 => a.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have c2 : Primrec fun a : List ℕ × w838412 => a.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have w430135 : Primrec fun a : List ℕ × w838412 => a.2.2.2.1 := Primrec.fst.comp c2
  have cm : Primrec fun a : List ℕ × w838412 => a.2.2.2.2.1 := Primrec.fst.comp (Primrec.snd.comp c2)
  have cf : Primrec fun a : List ℕ × w838412 => a.2.2.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp c2))
  have w908345 : Primrec fun a : List ℕ × w838412 => a.1.length := Primrec.list_length.comp Primrec.fst
  have hQ : Primrec fun a : List ℕ × w838412 => (a.2.2.2.1.map size).sum :=
    w839256 w430135 (w532994.comp Primrec.snd)
  have hF : Primrec fun a : List ℕ × w838412 => (a.2.2.2.2.2.1.map fun u => size u.1 + size u.2).sum :=
    w839256 cf (Primrec.nat_add.comp (w532994.comp (Primrec.fst.comp Primrec.snd))
      (w532994.comp (Primrec.snd.comp Primrec.snd)))
  have hD : Primrec fun a : List ℕ × w838412 => size a.2.1 := w532994.comp (Primrec.fst.comp Primrec.snd)
  unfold w336478
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.list_length.comp c1) cm) w908345)
      (Primrec.const 1)) hD) hQ) hF) (Primrec.nat_mul.comp w908345 cm)

theorem w772991 {α : Type} (l : List α) (d : α) (f : α → ℕ) (hd : f d = 0) (j : ℕ) :
    f (l.getD j d) ≤ (l.map f).sum := by
  by_cases h : j < l.length
  · rw [List.getD_eq_getElem _ _ h]
    exact List.le_sum_of_mem (List.mem_map.2 ⟨_, List.getElem_mem h, rfl⟩)
  · rw [List.getD_eq_default _ _ (not_lt.1 h), hd]
    exact Nat.zero_le _

section Bounds

variable (hB : w450958) {σ : Type}
include hB

theorem w586498 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : v992012 g P) : v992012 g' P :=
  (hB σ σ g g' P 0).1 h hP

theorem w002415 (g : ℕ) : v992012 g (1 : MvPolynomial σ ℤ) := by
  have := (hB σ σ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using this

theorem w248387 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 g P) (hQ : v992012 g' Q) :
    v992012 (g + g') (P * Q) :=
  (hB σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem w811306 {ι : Type} (s : Finset ι) (v : ι → σ) (m : ℕ) :
    v992012 (s.card * m) (∏ i ∈ s, (X (v i) : MvPolynomial σ ℤ) ^ m) := by
  have hX : ∀ i, v992012 m ((X (v i) : MvPolynomial σ ℤ) ^ m) := fun i => by
    simpa using (hB σ σ 1 1 (X (v i)) 0).2.2.2.2.2.2.2.1 ((hB σ σ 1 1 0 0).2.2.1 (v i)) m
  exact ((hB σ ι m m 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s _ fun i _ => hX i).2

end Bounds

end w439130.w824234.w287546
