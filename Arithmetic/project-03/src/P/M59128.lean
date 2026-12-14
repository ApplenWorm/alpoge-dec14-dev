import P.M77423

noncomputable section

namespace w439130.v447140.v204334

open w439130.v447140.v804606

def w441640 (B : ℕ → ℕ → ℕ) (k H : ℕ) : ℕ :=
  (Finset.range (k + 1)).sup fun n => (Finset.range (k.factorial + 1)).sup fun d =>
    w500123 n d (2 * B k H)

def w183705 (B N : ℕ → ℕ → ℕ) (k H : ℕ) : ℕ :=
  max (N k H) ((Finset.range (k + 1)).sup (fun n => (Finset.range (k.factorial + 1)).sup fun d =>
    w376929 n d (2 * B k H) * k * k * 3 ^ (d * (2 * B k H))) + 1)

variable {α : Type*} [Primcodable α]

private theorem w043436 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  refine (Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun a p => p.2 * a) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ b ih => simp only [ih, pow_succ]

private theorem w801120 : Primrec Nat.factorial := by
  refine (Primrec.nat_rec' (f := id) (g := fun _ : ℕ => 1) (h := fun _ p => (p.1 + 1) * p.2)
    Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
      (Primrec.snd.comp Primrec.snd))).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [id, Nat.factorial_succ] at ih ⊢; rw [ih]

private theorem w598181 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem w914910 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem w889276 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  w043436.to_comp.comp hf hg

private theorem w661826 {f : α → ℕ} (hf : Computable f) :
    Computable fun a => (f a).factorial :=
  w801120.to_comp.comp hf

private theorem w532436 {N : α → ℕ} {F : α → ℕ → ℕ} (hN : Computable N)
    (hF : Computable fun p : α × ℕ => F p.1 p.2) :
    Computable fun a => (Finset.range (N a)).sup (F a) := by
  refine (Computable.nat_rec (h := fun a p => max (F a p.1) p.2) hN (.const 0)
    (Primrec.nat_max.to_comp.comp
      (hF.comp (Computable.pair .fst (Computable.fst.comp .snd)))
      (Computable.snd.comp .snd))).of_eq fun a => ?_
  generalize N a = m
  induction m with
  | zero => rfl
  | succ m ih => rw [Finset.range_add_one, Finset.sup_insert, ← ih]

private theorem w438554 {d : α → ℕ} (hd : Computable d) :
    Computable fun a => w601773 (d a) := by
  unfold w601773
  exact w914910 (w914910 (.const 4) (w889276 hd (.const 2)))
    (w889276 (w598181 (w889276 (.const 2)
      (w598181 hd (.const 2))) (.const 1)) (w598181 hd (.const 1)))

private theorem w042187 {n d h : α → ℕ} (hn : Computable n)
    (hd : Computable d) (hh : Computable h) :
    Computable fun a => w803121 (n a) (d a) (h a) := by
  have hL := w438554 hd
  unfold w803121
  exact w598181 (w889276 (w598181 (w598181 (w914910
    (w914910 hn hh) hL) (w914910 (.const 2) hn)) (.const 2)) hn)
    (.const 1)

private theorem w178273 {n b : α → ℕ} (hn : Computable n)
    (hb : Computable b) :
    Computable fun a => w684701 (n a) (b a) := by
  unfold w684701
  exact w914910 (w661826 hn) (w889276 (w598181 hb (.const 1)) hn)

private theorem w335458 {n k : α → ℕ} (hn : Computable n) (hk : Computable k) :
    Computable fun a => w496017 (n a) (k a) := by
  unfold w496017
  exact w914910 (w914910 (.const 16)
    (w889276 (w598181 hn (.const 1)) (.const 2)))
    (w889276 hk (.const 4))

private theorem w682738 {n k κ : α → ℕ} (hn : Computable n)
    (hk : Computable k) (hκ : Computable κ) :
    Computable fun a => w850194 (n a) (k a) (κ a) := by
  have hR := w335458 hn hk
  unfold w850194
  exact w598181 (w914910 (w914910 (.const 4) hκ)
    (w889276 (w598181 (w914910 (.const 2) hR) (.const 1)) hn))
    (.const 1)

private theorem w585840 {s D : α → ℕ} (hs : Computable s) (hD : Computable D) :
    Computable fun a => w518697 (s a) (D a) := by
  unfold w518697
  exact w598181 (w914910 (w914910 (.const 2) hs) hD) (.const 1)

private theorem w964853 {s D : α → ℕ} (hs : Computable s)
    (hD : Computable D) :
    Computable fun a => w958964 (s a) (D a) := by
  unfold w958964
  exact w914910 (w598181 (w914910 hs (w598181 (w598181
    (w914910 (w914910 (.const 2) hs) hD) (w914910 (.const 2) hD))
    (.const 1))) (.const 1)) (w598181 hs (.const 1))

private theorem w326612 {s m D h : α → ℕ} (hs : Computable s) (hm : Computable m)
    (hD : Computable D) (hh : Computable h) :
    Computable fun a => w084524 (s a) (m a) (D a) (h a) := by
  have hT := w964853 hs hD
  unfold w084524
  exact w914910 hm (w598181 (w598181 (w914910
    (w889276 (w598181 hm (.const 1)) hT)
    (w598181 (w914910 hT (w598181 (w598181 hh hD) (.const 1)))
      (.const 1))) hh) (.const 1))

private theorem w856504 {N T h : α → ℕ} (hN : Computable N) (hT : Computable T)
    (hh : Computable h) : Computable fun a => w439661 (N a) (T a) (h a) := by
  unfold w439661
  exact w914910 (w914910 (w661826 hN)
    (w889276 (w598181 hT (.const 2)) hN))
    (w598181 (w914910 hN hh) (.const 1))

private theorem w208849 {d s m D h : α → ℕ} (hd : Computable d)
    (hs : Computable s) (hm : Computable m) (hD : Computable D) (hh : Computable h) :
    Computable fun a => w055708 (d a) (s a) (m a) (D a) (h a) := by
  have hB := w585840 hs hD
  have hN : Computable fun a => (2 * w518697 (s a) (D a)) ^ s a :=
    w889276 (w914910 (.const 2) hB) hs
  have w557112 := w856504 hN (w964853 hs hD)
    (w326612 hs hm hD hh)
  unfold w055708
  exact w914910 (w598181 hN (.const 1)) (w889276 (.const 3)
    (w914910 (w914910 (.const 2) hd) w557112))

private theorem w980719 {d : α → ℕ} (hd : Computable d) :
    Computable fun a => w026530 (d a) := by
  unfold w026530
  exact w889276 (w914910 (.const 2) hd) (w598181 hd (.const 1))

private theorem w486500 {n d h : α → ℕ} (hn : Computable n)
    (hd : Computable d) (hh : Computable h) :
    Computable fun a => w500123 (n a) (d a) (h a) := by
  have hL := w980719 hd
  have hν : Computable fun a => 2 * h a * w026530 (d a) :=
    w914910 (w914910 (.const 2) hh) hL
  have hc : Computable fun a => 2 * h a + 2 * h a * w026530 (d a) + 2 :=
    w598181 (w598181 (w914910 (.const 2) hh) hν) (.const 2)
  have hδ := w208849 hd hn (w914910 (.const 2) hn)
    (w178273 hn (w042187 hn hd hν)) hc
  have hk : Computable fun a => 4 * n a * 3 ^ (d a * (2 * h a + 2 * h a * w026530 (d a) + 2)) *
      w055708 (d a) (n a) (2 * n a)
        (w684701 (n a) (w803121 (n a) (d a) (2 * h a * w026530 (d a))))
        (2 * h a + 2 * h a * w026530 (d a) + 2) + 1 :=
    w598181 (w914910 (w914910 (w914910 (.const 4) hn)
      (w889276 (.const 3) (w914910 hd hc))) hδ) (.const 1)
  have hR := w335458 hn hk
  have hW := w682738 hn hk (w889276 (.const 3)
    (w914910 hd (w598181 (w914910 (w914910 hn hR) hν)
      (.const 1))))
  unfold w500123
  exact w914910 (w914910 (.const 2) hL) (w598181 hW (.const 2))

private theorem w567371 {n d h : α → ℕ} (hn : Computable n)
    (hd : Computable d) (hh : Computable h) :
    Computable fun a => w376929 (n a) (d a) (h a) := by
  have hL := w980719 hd
  have hν : Computable fun a => 2 * h a * w026530 (d a) :=
    w914910 (w914910 (.const 2) hh) hL
  have hc : Computable fun a => 2 * h a + 2 * h a * w026530 (d a) + 2 :=
    w598181 (w598181 (w914910 (.const 2) hh) hν) (.const 2)
  have hδ := w208849 hd hn (w914910 (.const 2) hn)
    (w178273 hn (w042187 hn hd hν)) hc
  unfold w376929
  exact w914910 (w914910 (.const 4) hδ) (w889276 (.const 3) (w914910 hd hh))

theorem w757244 {B : ℕ → ℕ → ℕ} (hB : Computable₂ B) :
    Computable₂ (w441640 B) := by
  have hh : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => 2 * B q.1.1.1 q.1.1.2 :=
    w914910 (.const 2) (hB.comp (Computable.fst.comp (Computable.fst.comp .fst))
      (Computable.snd.comp (Computable.fst.comp .fst)))
  have w660186 : Computable fun p : (ℕ × ℕ) × ℕ => (Finset.range (p.1.1.factorial + 1)).sup
      fun d => w500123 p.2 d (2 * B p.1.1 p.1.2) :=
    w532436 (N := fun p : (ℕ × ℕ) × ℕ => p.1.1.factorial + 1)
      (F := fun p d => w500123 p.2 d (2 * B p.1.1 p.1.2))
      (w598181 (w661826 (Computable.fst.comp .fst)) (.const 1))
      (w486500 (Computable.snd.comp .fst) .snd hh)
  exact w532436 (N := fun p : ℕ × ℕ => p.1 + 1)
    (F := fun p n => (Finset.range (p.1.factorial + 1)).sup fun d =>
      w500123 n d (2 * B p.1 p.2))
    (w598181 .fst (.const 1)) w660186

theorem w772793 {B N : ℕ → ℕ → ℕ} (hB : Computable₂ B) (hN : Computable₂ N) :
    Computable₂ (w183705 B N) := by
  have hh : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => 2 * B q.1.1.1 q.1.1.2 :=
    w914910 (.const 2) (hB.comp (Computable.fst.comp (Computable.fst.comp .fst))
      (Computable.snd.comp (Computable.fst.comp .fst)))
  have hk : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.1.1 :=
    Computable.fst.comp (Computable.fst.comp .fst)
  have w220495 : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
      w376929 q.1.2 q.2 (2 * B q.1.1.1 q.1.1.2) * q.1.1.1 * q.1.1.1 *
        3 ^ (q.2 * (2 * B q.1.1.1 q.1.1.2)) :=
    w914910 (w914910 (w914910
      (w567371 (Computable.snd.comp .fst) .snd hh) hk) hk)
      (w889276 (.const 3) (w914910 .snd hh))
  have w660186 : Computable fun p : (ℕ × ℕ) × ℕ => (Finset.range (p.1.1.factorial + 1)).sup
      fun d => w376929 p.2 d (2 * B p.1.1 p.1.2) * p.1.1 * p.1.1 *
        3 ^ (d * (2 * B p.1.1 p.1.2)) :=
    w532436 (N := fun p : (ℕ × ℕ) × ℕ => p.1.1.factorial + 1)
      (F := fun p d => w376929 p.2 d (2 * B p.1.1 p.1.2) * p.1.1 * p.1.1 *
        3 ^ (d * (2 * B p.1.1 p.1.2)))
      (w598181 (w661826 (Computable.fst.comp .fst)) (.const 1)) w220495
  have hout : Computable fun p : ℕ × ℕ => (Finset.range (p.1 + 1)).sup fun n =>
      (Finset.range (p.1.factorial + 1)).sup fun d =>
        w376929 n d (2 * B p.1 p.2) * p.1 * p.1 * 3 ^ (d * (2 * B p.1 p.2)) :=
    w532436 (N := fun p : ℕ × ℕ => p.1 + 1)
      (F := fun p n => (Finset.range (p.1.factorial + 1)).sup fun d =>
        w376929 n d (2 * B p.1 p.2) * p.1 * p.1 * 3 ^ (d * (2 * B p.1 p.2)))
      (w598181 .fst (.const 1)) w660186
  exact Primrec.nat_max.to_comp.comp hN (w598181 hout (.const 1))

end w439130.v447140.v204334
