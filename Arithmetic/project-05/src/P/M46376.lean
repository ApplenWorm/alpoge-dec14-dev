module

public import P.M76318

@[expose] public section

namespace w387988.w703637

open Finset

variable {α : Type}

private def w137812 (m : ℕ → α → α) (n : ℕ) (x : α) : ℕ → α
  | 0 => x
  | k + 1 => m (n - 1 - k) (w137812 m n x k)

private def w351216 (g : α → ℕ) (m : ℕ → α → α) (step : ℕ → α → ℕ → ℕ) (n : ℕ) (x : α) :
    ℕ → ℕ
  | 0 => g (w137812 m n x n)
  | j + 1 => step j (w137812 m n x (n - 1 - j)) (w351216 g m step n x j)

private theorem w554692 (m : ℕ → α → α) {n j : ℕ} (x : α) (hj : j + 1 ≤ n) :
    w137812 m n x (n - j) = m j (w137812 m n x (n - 1 - j)) := by
  obtain ⟨k, hk⟩ : ∃ k, n - j = k + 1 := ⟨n - 1 - j, by omega⟩
  rw [hk, w137812, show n - 1 - k = j by omega, show n - 1 - j = k by omega]

private theorem w591299 {f : ℕ → α → ℕ} {g : α → ℕ} {m : ℕ → α → α}
    {step : ℕ → α → ℕ → ℕ} (h0 : ∀ y, f 0 y = g y)
    (hs : ∀ l y, f (l + 1) y = step l y (f l (m l y))) (n : ℕ) (x : α) :
    ∀ j, j ≤ n → w351216 g m step n x j = f j (w137812 m n x (n - j))
  | 0, _ => by rw [w351216, h0, Nat.sub_zero]
  | j + 1, hj => by
    rw [w351216, w591299 h0 hs n x j (by omega), w554692 m x hj, hs,
      show n - (j + 1) = n - 1 - j by omega]

variable [Primcodable α]

private theorem w252459 : Primrec₂ fun a n : ℕ => a ^ n := by
  refine (Primrec.nat_rec (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂).of_eq ?_
  intro a n
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ, ih]

private theorem w598181 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem w914910 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem w889276 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  w252459.to_comp.comp hf hg

private theorem w149688 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

private theorem w739805 {f : α → ℕ} (hf : Computable f) : Computable fun a => f a + 1 :=
  w598181 hf (Computable.const 1)

private theorem w988441 {t : α → ℕ → ℕ} (ht : Computable fun p : α × ℕ => t p.1 p.2)
    {r : α → ℕ} (hr : Computable r) : Computable fun a => ∑ i ∈ range (r a), t a i := by
  refine (Computable.nat_rec (f := r) (g := fun _ => 0) (h := fun a q => q.2 + t a q.1) hr
    (Computable.const 0) (w598181 (Computable.snd.comp Computable.snd)
      (ht.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))).to₂).of_eq ?_
  intro a
  dsimp only
  induction r a with
  | zero => rfl
  | succ k ih => rw [sum_range_succ, ← ih]

private theorem w346252 {m : ℕ → α → α}
    (hm : Computable fun p : ℕ × α => m p.1 p.2) :
    Computable fun q : (ℕ × α) × ℕ => w137812 m q.1.1 q.1.2 q.2 := by
  have w087246 : Computable fun q : (ℕ × α) × ℕ => q.1 := Computable.fst
  have w105579 : Computable fun q : (ℕ × α) × ℕ => q.2 := Computable.snd
  have r1 : Computable fun r : ((ℕ × α) × ℕ) × ℕ × α => r.1 := Computable.fst
  have r2 : Computable fun r : ((ℕ × α) × ℕ) × ℕ × α => r.2 := Computable.snd
  have hd := w149688 (w149688 (Computable.fst.comp (Computable.fst.comp r1))
    (Computable.const 1)) (Computable.fst.comp r2)
  have hnext := hm.comp (hd.pair (Computable.snd.comp r2))
  refine (Computable.nat_rec (f := fun q : (ℕ × α) × ℕ => q.2) (g := fun q => q.1.2)
    (h := fun q p => m (q.1.1 - 1 - p.1) p.2) w105579 (Computable.snd.comp w087246) hnext.to₂).of_eq ?_
  rintro ⟨⟨n, x⟩, k⟩
  dsimp only
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (m (n - 1 - k)) ih

private theorem w373862 {g : α → ℕ} {m : ℕ → α → α} {step : ℕ → α → ℕ → ℕ}
    (hg : Computable g) (hm : Computable fun p : ℕ × α => m p.1 p.2)
    (w424931 : Computable fun p : ℕ × α × ℕ => step p.1 p.2.1 p.2.2) :
    Computable fun q : (ℕ × α) × ℕ => w351216 g m step q.1.1 q.1.2 q.2 := by
  have hA := w346252 hm
  have w087246 : Computable fun q : (ℕ × α) × ℕ => q.1 := Computable.fst
  have w105579 : Computable fun q : (ℕ × α) × ℕ => q.2 := Computable.snd
  have r1 : Computable fun r : ((ℕ × α) × ℕ) × ℕ × ℕ => r.1 := Computable.fst
  have r2 : Computable fun r : ((ℕ × α) × ℕ) × ℕ × ℕ => r.2 := Computable.snd
  have w792734 := Computable.fst.comp r1
  have w727754 := Computable.fst.comp r2
  have hbase := hg.comp (hA.comp (w087246.pair (Computable.fst.comp w087246)))
  have hd := w149688 (w149688 (Computable.fst.comp w792734) (Computable.const 1)) w727754
  have hnext := w424931.comp (w727754.pair ((hA.comp (w792734.pair hd)).pair (Computable.snd.comp r2)))
  refine (Computable.nat_rec (f := fun q : (ℕ × α) × ℕ => q.2)
    (g := fun q => g (w137812 m q.1.1 q.1.2 q.1.1))
    (h := fun q p => step p.1 (w137812 m q.1.1 q.1.2 (q.1.1 - 1 - p.1)) p.2) w105579
    hbase hnext.to₂).of_eq ?_
  rintro ⟨⟨n, x⟩, k⟩
  dsimp only
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (step k (w137812 m n x (n - 1 - k))) ih

private theorem w116891 {f : ℕ → α → ℕ} {g : α → ℕ} {m : ℕ → α → α}
    {step : ℕ → α → ℕ → ℕ} (hg : Computable g) (hm : Computable fun p : ℕ × α => m p.1 p.2)
    (w424931 : Computable fun p : ℕ × α × ℕ => step p.1 p.2.1 p.2.2) (h0 : ∀ y, f 0 y = g y)
    (hs : ∀ l y, f (l + 1) y = step l y (f l (m l y))) :
    Computable fun p : ℕ × α => f p.1 p.2 := by
  have w759487 : Computable fun p : ℕ × α => p := Computable.id
  have hfst : Computable fun p : ℕ × α => p.1 := Computable.fst
  refine ((w373862 hg hm w424931).comp (w759487.pair hfst)).of_eq fun p => ?_
  change w351216 g m step p.1 p.2 p.1 = f p.1 p.2
  rw [w591299 h0 hs p.1 p.2 p.1 le_rfl, Nat.sub_self, w137812]

private theorem w296564 {n e H : α → ℕ} (hn : Computable n) (he : Computable e)
    (hH : Computable H) : Computable fun x => w924002 (n x) (e x) (H x) :=
  w914910 (w889276 (Computable.const 2) (w889276 (w739805 he) hn))
    (w914910 (w889276 (w739805 he) hn) hH)

private theorem w498060 {e : α → ℕ} (he : Computable e) :
    Computable fun x => w133703 (e x) :=
  w598181 (w914910 (w914910 (Computable.const 2) he) he) he

private theorem w349203 {n e H : α → ℕ} (hn : Computable n) (he : Computable e)
    (hH : Computable H) : Computable fun x => w760634 (n x) (e x) (H x) :=
  w889276
    (w914910
     (w914910
      (w914910 (w739805 (w914910 (Computable.const 2) he))
       (w889276
        (w739805 (w914910 (w914910 (Computable.const 2) he) he)) hn))
      (w739805 he)) hH) (w739805 (w914910 (Computable.const 2) he))

private theorem w452394 {e : α → ℕ} (he : Computable e) :
    Computable fun x => w700048 (e x) :=
  w598181 (w498060 he) he

private theorem w155306 {n e H : α → ℕ} (hn : Computable n) (he : Computable e)
    (hH : Computable H) : Computable fun x => w140487 (n x) (e x) (H x) :=
  w914910 (w914910 (w889276 (w739805 he) hn) hH)
    (w349203 hn he hH)

private theorem w307503 {s e : α → ℕ} (hs : Computable s) (he : Computable e) :
    Computable fun x => w986041 (s x) (e x) :=
  w914910 hs (w498060 he)

private theorem w042963 {s n e H : α → ℕ} (hs : Computable s) (hn : Computable n)
    (he : Computable e) (hH : Computable H) :
    Computable fun x => w599867 (s x) (n x) (e x) (H x) := by
  have base : Computable fun p : ℕ × ℕ × ℕ × ℕ =>
      w599867 p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    have w586492 : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
    have g1 : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have g2 : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
    have mt : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2 := Computable.snd
    have m1 := w586492.comp mt
    have w066881 := g1.comp mt
    have w894543 := g2.comp mt
    have st : Computable fun p : ℕ × (ℕ × ℕ × ℕ) × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have s1 := w586492.comp st
    have s2 := g1.comp st
    have w624511 := g2.comp st
    have w886459 : Computable fun p : ℕ × (ℕ × ℕ × ℕ) × ℕ => p.2.2 := Computable.snd.comp Computable.snd
    refine w116891
      (f := fun s (x : ℕ × ℕ × ℕ) => w599867 s x.1 x.2.1 x.2.2)
      (g := fun x => x.2.2)
      (m := fun _ x => (x.1, x.2.1, w924002 (x.1 + 1) x.2.1 x.2.2))
      (step := fun _ x v => (w133703 x.2.1 + 1) ^ x.1 *
        w760634 x.1 x.2.1 (w924002 (x.1 + 1) x.2.1 x.2.2) * v + x.2.2)
      ?_ ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)
    · exact g2
    · exact Computable.pair m1
              (Computable.pair w066881 (w296564 (w739805 m1) w066881 w894543))
    · exact w598181
              (w914910
               (w914910 (w889276 (w739805 (w498060 s2)) s1)
                (w349203 s1 s2
                 (w296564 (w739805 s1) s2 w624511))) w886459) w624511
  exact base.comp (hs.pair (hn.pair (he.pair hH)))

private theorem w104087 {n e : α → ℕ} (hn : Computable n) (he : Computable e) :
    Computable fun x => w272659 (n x) (e x) :=
  w914910 (w889276 (Computable.const 2) hn) (w739805 he)

private theorem w174512 {n E w619460 e a : α → ℕ} (hn : Computable n)
    (hE : Computable E) (w921091 : Computable w619460) (he : Computable e) (ha : Computable a) :
    Computable fun x => w558849 (n x) (E x) (w619460 x) (e x) (a x) :=
  w598181
    (w598181
     (w598181 w921091
      (w914910 (w914910 (Computable.const 2) he) (w104087 hn hE)))
     (w104087 hn hE))
    (w914910 (w914910 (Computable.const 2) he)
     (w739805 (w914910 (w739805 ha) (w739805 hE))))

private theorem w289166 {n E w619460 a z : α → ℕ} (hn : Computable n)
    (hE : Computable E) (w921091 : Computable w619460) (ha : Computable a) (hz : Computable z) :
    Computable fun x => w425729 (n x) (E x) (w619460 x) (a x) (z x) :=
  w739805
    (w598181 (w889276 hz (w739805 ha))
     (w914910 (w914910 (w889276 (w739805 hE) hn) w921091)
      (w889276 (Computable.const 2) hE)))

private theorem w667044 {n s e H a : α → ℕ} (hn : Computable n) (hs : Computable s)
    (he : Computable e) (hH : Computable H) (ha : Computable a) :
    Computable fun x => w707188 (n x) (s x) (e x) (H x) (a x) := by
  have base : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ =>
      w707188 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    have w586492 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
    have g1 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have g2 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have w731638 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2 :=
      Computable.snd.comp (Computable.snd.comp Computable.snd)
    have mt : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2 := Computable.snd
    have m1 := w586492.comp mt
    have w066881 := g1.comp mt
    have w894543 := g2.comp mt
    have w258653 := w731638.comp mt
    have s0 : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.1 := Computable.fst
    have st : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.1 :=
      Computable.fst.comp Computable.snd
    have s1 := w586492.comp st
    have s2 := g1.comp st
    have w624511 := g2.comp st
    have w886459 := w731638.comp st
    have w407511 : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.2 :=
      Computable.snd.comp Computable.snd
    refine w116891
      (f := fun n (x : ℕ × ℕ × ℕ × ℕ) => w707188 n x.1 x.2.1 x.2.2.1 x.2.2.2)
      (g := fun x => x.2.2.1)
      (m := fun _ x => (x.1 * (x.2.1 + 1), x.2.1, x.2.2.1, x.2.2.2))
      (step := fun n x v => v +
        x.1 * w558849 n (w986041 x.1 x.2.1) (w599867 x.1 n x.2.1 x.2.2.1) x.2.1
          x.2.2.2)
      ?_ ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)
    · exact g2
    · exact Computable.pair (w914910 m1 (w739805 w066881))
              (Computable.pair w066881 (Computable.pair w894543 w258653))
    · exact w598181 w407511
              (w914910 s1
               (w174512 s0 (w307503 s1 s2)
                (w042963 s1 s0 s2 w624511) s2 w886459))
  exact base.comp (hn.pair (hs.pair (he.pair (hH.pair ha))))

private theorem w149716 {n s e H a z : α → ℕ} (hn : Computable n)
    (hs : Computable s) (he : Computable e) (hH : Computable H) (ha : Computable a)
    (hz : Computable z) :
    Computable fun x => w957334 (n x) (s x) (e x) (H x) (a x) (z x) := by
  have base : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      w957334 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 := by
    have w586492 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
    have g1 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have g2 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have w731638 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
    have w969539 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2 :=
      Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
    have mt : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2 := Computable.snd
    have m1 := w586492.comp mt
    have w066881 := g1.comp mt
    have w894543 := g2.comp mt
    have w258653 := w731638.comp mt
    have w743280 := w969539.comp mt
    have s0 : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => p.1 := Computable.fst
    have st : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.1 :=
      Computable.fst.comp Computable.snd
    have s1 := w586492.comp st
    have s2 := g1.comp st
    have w624511 := g2.comp st
    have w886459 := w731638.comp st
    have w407511 := w969539.comp st
    have w215507 : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.2 :=
      Computable.snd.comp Computable.snd
    refine w116891
      (f := fun n (x : ℕ × ℕ × ℕ × ℕ × ℕ) =>
        w957334 n x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      (g := fun _ => 0)
      (m := fun _ x => (x.1 * (x.2.1 + 1), x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2))
      (step := fun n x v => v +
        w425729 n (w986041 x.1 x.2.1) (w599867 x.1 n x.2.1 x.2.2.1)
          x.2.2.2.1 x.2.2.2.2)
      ?_ ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)
    · exact Computable.const 0
    · exact Computable.pair (w914910 m1 (w739805 w066881))
              (Computable.pair w066881 (Computable.pair w894543 (Computable.pair w258653 w743280)))
    · exact w598181 w215507
              (w289166 s0 (w307503 s1 s2)
               (w042963 s1 s0 s2 w624511) w886459 w407511)
  exact base.comp (hn.pair (hs.pair (he.pair (hH.pair (ha.pair hz)))))

private theorem w515147 {r A a : α → ℕ} (hr : Computable r) (hA : Computable A)
    (ha : Computable a) : Computable fun x => w841892 (r x) (A x) (a x) :=
  w914910 hr
    (w914910 (w914910 (w914910 (Computable.const 2) hr) (w739805 ha))
     (w739805
      (w598181
       (w914910 (Computable.const 3)
        (w598181 (w598181 (w739805 hr) hA)
         (w598181 (w739805 (Computable.const 1)) (Computable.const 2))))
       (w914910
        (w914910 (Computable.const 2) (w889276 hr (Computable.const 2)))
        (w598181 (Computable.const 2) hA)))))

private theorem w590110 {r b : α → ℕ} (hr : Computable r) (hb : Computable b) :
    Computable fun x => w870271 (r x) (b x) :=
  w914910 (w914910 (Computable.const 18) (w739805 hr)) (w739805 hb)

private theorem w785923 {r A a b : α → ℕ} (hr : Computable r)
    (hA : Computable A) (ha : Computable a) (hb : Computable b) :
    Computable fun x => w265559 (r x) (A x) (a x) (b x) :=
  w739805
    (w914910 (w914910 (Computable.const 6) (w515147 hr hA ha))
     (w739805 hb))

private theorem w086487 {C : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Computable fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) {s J : α → ℕ}
    (hs : Computable s) (w513829 : Computable J) : Computable fun x => w202822 C (s x) (J x) :=
  w598181 (hC.comp (w513829.pair ((w889276 w513829 w513829).pair (hs.pair (Computable.const 0)))))
    (w914910 w513829 w513829)

private theorem w582257 {C : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Computable fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) {r a J : α → ℕ}
    (hr : Computable r) (ha : Computable a) (w513829 : Computable J) :
    Computable fun x => w355191 C (r x) (a x) (J x) := by
  have hi : Computable fun p : α × ℕ => p.2 := Computable.snd
  have hJ' : Computable fun p : α × ℕ => J p.1 := w513829.comp Computable.fst
  have hsum : Computable fun x => ∑ i ∈ range (r x + 1), w202822 C i (J x) :=
    w988441 (t := fun x i => w202822 C i (J x))
      (w086487 hC hi hJ') (w739805 hr)
  exact w598181
          (w889276 (Computable.const 3)
           (w598181
            (w598181 (Computable.const 4)
             (w914910 (w914910 (Computable.const 2) w513829) w513829)) hsum))
          (w889276 (w739805 w513829)
           (w914910 (Computable.const 2) (w739805 ha)))

private theorem w450749 {C : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Computable fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) {r A a b z : α → ℕ}
    (hr : Computable r) (hA : Computable A) (ha : Computable a) (hb : Computable b)
    (hz : Computable z) :
    Computable fun x => w675055 C (r x) (A x) (a x) (b x) (z x) :=
  w598181
    (w598181
     (w598181
      (w582257 hC hr ha (w785923 hr hA ha hb))
      (w889276 hz (w914910 (Computable.const 2) (w739805 ha))))
     (w889276
      (w914910 (w914910 (Computable.const 6) (w739805 hb))
       (w598181 (w515147 hr hA ha)
        (w914910 hr (w785923 hr hA ha hb)))) (w739805 ha)))
    (w785923 hr hA ha hb)

private theorem w733079 {n e H a b : α → ℕ} (hn : Computable n) (he : Computable e)
    (hH : Computable H) (ha : Computable a) (hb : Computable b) :
    Computable fun x => w060991 (n x) (e x) (H x) (a x) (b x) := by
  have base : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ =>
      w060991 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    have w586492 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
    have g1 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have g2 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have w731638 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2 :=
      Computable.snd.comp (Computable.snd.comp Computable.snd)
    have m0 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
    have mt : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2 := Computable.snd
    have m1 := w586492.comp mt
    have w066881 := g1.comp mt
    have w894543 := g2.comp mt
    have w258653 := w731638.comp mt
    have s0 : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.1 := Computable.fst
    have st : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.1 :=
      Computable.fst.comp Computable.snd
    have s1 := w586492.comp st
    have s2 := g1.comp st
    have w624511 := g2.comp st
    have w886459 := w731638.comp st
    have w407511 : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.2 :=
      Computable.snd.comp Computable.snd
    refine w116891
      (f := fun n (x : ℕ × ℕ × ℕ × ℕ) => w060991 n x.1 x.2.1 x.2.2.1 x.2.2.2)
      (g := fun x => x.2.1)
      (m := fun n x => (x.1, w924002 (n + 1) x.1 x.2.1, x.2.2.1, 4 * x.2.2.2 + 3))
      (step := fun n x v => v +
        4 * (x.2.2.2 + 1) * w707188 (n + 1) 2 x.1 (w924002 (n + 1) x.1 x.2.1) x.2.2.1 +
        4 * (x.2.2.2 + 1) * w707188 (n + 1) 2 (w700048 x.1)
          (w140487 n x.1 (w924002 (n + 1) x.1 x.2.1)) x.2.2.1 +
        w870271 x.1 (4 * x.2.2.2 + 3))
      ?_ ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)
    · exact g1
    · exact Computable.pair m1
              (Computable.pair (w296564 (w739805 m0) m1 w066881)
               (Computable.pair w894543
                (w598181 (w914910 (Computable.const 4) w258653) (Computable.const 3))))
    · exact w598181
              (w598181
               (w598181 w407511
                (w914910 (w914910 (Computable.const 4) (w739805 w886459))
                 (w667044 (w739805 s0) (Computable.const 2) s1
                  (w296564 (w739805 s0) s1 s2) w624511)))
               (w914910 (w914910 (Computable.const 4) (w739805 w886459))
                (w667044 (w739805 s0) (Computable.const 2)
                 (w452394 s1)
                 (w155306 s0 s1 (w296564 (w739805 s0) s1 s2))
                 w624511)))
              (w590110 s1
               (w598181 (w914910 (Computable.const 4) w886459) (Computable.const 3)))
  exact base.comp (hn.pair (he.pair (hH.pair (ha.pair hb))))

private theorem w995583 {C : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Computable fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) {n e H a b : α → ℕ}
    (hn : Computable n) (he : Computable e) (hH : Computable H) (ha : Computable a)
    (hb : Computable b) : Computable fun x => w315261 C (n x) (e x) (H x) (a x) (b x) := by
  have base : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ =>
      w315261 C p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    have w586492 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
    have g1 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have g2 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have w731638 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2 :=
      Computable.snd.comp (Computable.snd.comp Computable.snd)
    have m0 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
    have mt : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2 := Computable.snd
    have m1 := w586492.comp mt
    have w066881 := g1.comp mt
    have w894543 := g2.comp mt
    have w258653 := w731638.comp mt
    have s0 : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.1 := Computable.fst
    have st : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.1 :=
      Computable.fst.comp Computable.snd
    have s1 := w586492.comp st
    have s2 := g1.comp st
    have w624511 := g2.comp st
    have w886459 := w731638.comp st
    have w407511 : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.2 :=
      Computable.snd.comp Computable.snd
    refine w116891
      (f := fun n (x : ℕ × ℕ × ℕ × ℕ) => w315261 C n x.1 x.2.1 x.2.2.1 x.2.2.2)
      (g := fun _ => 0)
      (m := fun n x => (x.1, w924002 (n + 1) x.1 x.2.1, x.2.2.1, 4 * x.2.2.2 + 3))
      (step := fun n x v => v +
        w957334 (n + 1) 2 x.1 (w924002 (n + 1) x.1 x.2.1) x.2.2.1
          (w060991 (n + 1) x.1 x.2.1 x.2.2.1 x.2.2.2) +
        w957334 (n + 1) 2 (w700048 x.1)
          (w140487 n x.1 (w924002 (n + 1) x.1 x.2.1)) x.2.2.1
          (w060991 (n + 1) x.1 x.2.1 x.2.2.1 x.2.2.2) +
        w675055 C x.1 (x.1 + 1) x.2.2.1 (4 * x.2.2.2 + 3)
          (w060991 (n + 1) x.1 x.2.1 x.2.2.1 x.2.2.2) +
        (x.1 + 1) ^ (n + 1) * w924002 (n + 1) x.1 x.2.1 + 2)
      ?_ ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)
    · exact Computable.const 0
    · exact Computable.pair m1
              (Computable.pair (w296564 (w739805 m0) m1 w066881)
               (Computable.pair w894543
                (w598181 (w914910 (Computable.const 4) w258653) (Computable.const 3))))
    · exact w598181
              (w598181
               (w598181
                (w598181
                 (w598181 w407511
                  (w149716 (w739805 s0) (Computable.const 2) s1
                   (w296564 (w739805 s0) s1 s2) w624511
                   (w733079 (w739805 s0) s1 s2 w624511 w886459)))
                 (w149716 (w739805 s0) (Computable.const 2)
                  (w452394 s1)
                  (w155306 s0 s1 (w296564 (w739805 s0) s1 s2))
                  w624511 (w733079 (w739805 s0) s1 s2 w624511 w886459)))
                (w450749 hC s1 (w739805 s1) w624511
                 (w598181 (w914910 (Computable.const 4) w886459) (Computable.const 3))
                 (w733079 (w739805 s0) s1 s2 w624511 w886459)))
               (w914910 (w889276 (w739805 s1) (w739805 s0))
                (w296564 (w739805 s0) s1 s2))) (Computable.const 2)
  exact base.comp (hn.pair (he.pair (hH.pair (ha.pair hb))))

theorem w669232 : w538461 := by
  intro C hC
  have q0 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
  have w087246 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have w105579 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have w358612 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have w862949 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2.1 :=
    Computable.fst.comp
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  have w343697 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2.2 :=
    Computable.snd.comp
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  exact w598181
          (w995583 hC q0 w087246 w105579 w862949
           (w598181 (w914910 (Computable.const 3) w343697) (Computable.const 2)))
          (w889276
           (w739805
            (w914910
             (w914910 (w914910 (Computable.const 6) q0) (w739805 w343697))
             (w889276 (Computable.const 4)
              (w914910 w358612
               (w733079 q0 w087246 w105579 w862949
                (w598181 (w914910 (Computable.const 3) w343697) (Computable.const 2)))))))
           (w739805 w862949))

end w387988.w703637
