import P.M06603

namespace w439130.v861911

namespace w749546

theorem w598181 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

theorem w914910 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

theorem w889276 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg

theorem w101003 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => max (f a) (g a) :=
  Primrec.nat_max.to_comp.comp hf hg

theorem w203774 (f : ℕ → ℕ) (n j : ℕ) :
    f^[j] n = Nat.rec (motive := fun _ => ℕ) n (fun _ value => f value) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih]

theorem w908582 (g : ℕ → ℕ) (n : ℕ) :
    (Finset.range (n + 1)).sup g = Nat.rec (motive := fun _ => ℕ) (g 0) (fun k value => max (g (k + 1)) value) n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.range_add_one, Finset.sup_insert, ih]

theorem w291458 {α : Type} [Primcodable α] {g : α → ℕ → ℕ} {n : α → ℕ} (hg : Computable₂ g)
    (hn : Computable n) : Computable fun a => (Finset.range (n a + 1)).sup (g a) := by
  have step : Computable₂ fun (a : α) (q : ℕ × ℕ) => max (g a (q.1 + 1)) q.2 :=
    w101003 (hg.comp Computable.fst (w598181 (Computable.fst.comp Computable.snd) (Computable.const 1)))
      (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec hn (hg.comp Computable.id (Computable.const 0)) step).of_eq fun a =>
    (w908582 (g a) (n a)).symm

theorem w011035 {e : ℕ → ℕ} (he : Computable e) : Computable (w609506 e) := by
  have next : Computable fun n => e n + 1 := w598181 he (Computable.const 1)
  exact (w598181 Computable.id (w889276 next next)).of_eq fun n => rfl

theorem w493636 {e : ℕ → ℕ} (he : Computable e) : Computable₂ (w892801 e) := by
  have step : Computable₂ fun (_ : ℕ × ℕ) (q : ℕ × ℕ) => w609506 e q.2 :=
    (w011035 he).comp (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec Computable.snd Computable.fst step).of_eq fun p =>
    (w203774 (w609506 e) p.1 p.2).symm

theorem w157951 : Computable w297667 := by
  have three : Computable fun n : ℕ => n + 3 := w598181 Computable.id (Computable.const 3)
  have four : Computable fun n : ℕ => n + 4 := w598181 Computable.id (Computable.const 4)
  exact (w598181 (w598181 (w914910 three (w889276 four three)) Computable.id)
    (Computable.const 4)).of_eq fun n => rfl

theorem w424144 : Computable w724329 := by
  have two : Computable fun n : ℕ => n + 2 := w598181 Computable.id (Computable.const 2)
  exact (w889276 two (w914910 (Computable.const 2) (w889276 two (Computable.const 2)))).of_eq
    fun n => rfl

theorem w667735 : Computable fun n => w929594 3 (n + 2) := by
  have two : Computable fun n : ℕ => n + 2 := w598181 Computable.id (Computable.const 2)
  have null : Computable fun n : ℕ => w032286 3 (n + 2) :=
    (w598181 (w914910 (Computable.const 3) (w889276 two (Computable.const (2 ^ 3))))
      (Computable.const 1)).of_eq fun n => rfl
  exact (w889276 (w598181 null (Computable.const 1)) (Computable.const (2 * 3))).of_eq fun n => rfl

theorem w148441 {e : ℕ → ℕ} (he : Computable e) : Computable (v739766 e) := by
  have one : Computable fun n : ℕ => n + 1 := w598181 Computable.id (Computable.const 1)
  have size : Computable fun n => w892801 e (w297667 n) (w297667 n) :=
    (w493636 he).comp w157951 w157951
  exact (w598181 (w598181 (w598181 (w598181
    (w914910 one (w424144.comp size)) w157951) (Computable.const 1))
    (w914910 (Computable.const 8) (w889276 one (Computable.const 3))))
    (w914910 w667735 one)).of_eq fun n => rfl

theorem w713201 {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (he : Computable e) (hC : Computable₂ C) :
    Computable₂ (lift e C) := by
  have family : Computable₂ fun (p : ℕ × ℕ) (j : ℕ) => C (w892801 e (w297667 p.1) j) p.2 :=
    hC.comp ((w493636 he).comp (w157951.comp (Computable.fst.comp Computable.fst))
      Computable.snd) (Computable.snd.comp Computable.fst)
  exact (w291458 family (w157951.comp Computable.fst)).of_eq fun p => rfl

end w749546

open w749546 in
theorem w168218 : w749546 := fun _ _ he hC => ⟨w148441 he, w713201 he hC⟩

end w439130.v861911
