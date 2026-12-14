import P.M42140

noncomputable section

namespace w439130.v447140.v204334

open w439130.v447140.v804606

def w896344 (k b : ℕ) : ℕ :=
  (Finset.range (k + 1)).sup fun n => (Finset.range (k.factorial + 1)).sup fun d =>
    w044096 d n (2 * n)
      (w684701 n (w803121 n d (2 * (2 * b) * w026530 d))) k
      (2 * (2 * b) + 2 * (2 * b) * w026530 d + 2)

def w620422 (B N : ℕ → ℕ → ℕ) (k H : ℕ) : ℕ :=
  max (N k H) (w896344 k (B k H) + 1)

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

private theorem w980719 {d : α → ℕ} (hd : Computable d) :
    Computable fun a => w026530 (d a) := by
  unfold w026530
  exact w889276 (w914910 (.const 2) hd) (w598181 hd (.const 1))

private theorem w543625 {E h n : α → ℕ} (hE : Computable E) (hh : Computable h)
    (hn : Computable n) : Computable fun a => v840000 (E a) (h a) (n a) := by
  unfold v840000
  exact w914910 (w598181 hE (.const 1))
    (w598181 (w598181 hh (w914910 hE hn)) (.const 1))

private theorem w179744 {n H : α → ℕ} (hn : Computable n)
    (hH : Computable H) : Computable fun a => w758756 (n a) (H a) := by
  unfold w758756
  exact w914910 (w598181 hn (.const 1))
    (w598181 (w598181 (w598181 hH
      (w914910 (w598181 hn (.const 1)) hn))
      (w914910 (w889276 (.const 3) (w598181 hn (.const 1)))
        (w598181 hn (.const 1)))) (.const 1))

private theorem w524125 {s D E : α → ℕ} (hs : Computable s)
    (hD : Computable D) (hE : Computable E) :
    Computable fun a => w176973 (s a) (D a) (E a) := by
  unfold w176973
  exact w914910 (w889276 (w914910 (.const 2) (w585840 hs hD)) hs)
    (w914910 (w598181 (w964853 hs hD) (.const 1)) hE)

private theorem w696881 {d s m D E h : α → ℕ} (hd : Computable d)
    (hs : Computable s) (hm : Computable m) (hD : Computable D) (hE : Computable E)
    (hh : Computable h) :
    Computable fun a => w044096 (d a) (s a) (m a) (D a) (E a) (h a) := by
  have hn := w524125 hs hD hE
  have hH : Computable fun a => w363234 (s a) (m a) (D a) (E a) (h a) := by
    unfold w363234
    exact w179744 hn (w856504
      (w889276 (w914910 (.const 2) (w585840 hs hD)) hs)
      (w964853 hs hD)
      (w326612 hs hm hD (w543625 hE hh hn)))
  unfold w044096
  exact w914910 (w598181 hn (.const 1))
    (w889276 (.const 3) (w914910 (w914910 (.const 2) hd) hH))

private theorem w995190 : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
    w044096 q.2 q.1.2 (2 * q.1.2)
      (w684701 q.1.2 (w803121 q.1.2 q.2 (2 * (2 * q.1.1.2) * w026530 q.2)))
      q.1.1.1 (2 * (2 * q.1.1.2) + 2 * (2 * q.1.1.2) * w026530 q.2 + 2) := by
  have hk : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.1.1 :=
    Computable.fst.comp (Computable.fst.comp .fst)
  have hb : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => 2 * (2 * q.1.1.2) :=
    w914910 (.const 2) (w914910 (.const 2)
      (Computable.snd.comp (Computable.fst.comp .fst)))
  have hn : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.2 := Computable.snd.comp .fst
  have hd : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.2 := .snd
  have hT : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => w026530 q.2 := w980719 hd
  have w108647 : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => 2 * (2 * q.1.1.2) * w026530 q.2 :=
    w914910 hb hT
  have h2n : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => 2 * q.1.2 := w914910 (.const 2) hn
  have hD : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
      w684701 q.1.2 (w803121 q.1.2 q.2 (2 * (2 * q.1.1.2) * w026530 q.2)) :=
    w178273 hn (w042187 hn hd w108647)
  have hh : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
      2 * (2 * q.1.1.2) + 2 * (2 * q.1.1.2) * w026530 q.2 + 2 :=
    w598181 (w598181 hb w108647) (.const 2)
  exact w696881 hd hn h2n hD hk hh

private theorem w176814 : Computable₂ w896344 := by
  have w660186 : Computable fun q : (ℕ × ℕ) × ℕ => (Finset.range (q.1.1.factorial + 1)).sup fun d =>
      w044096 d q.2 (2 * q.2)
        (w684701 q.2 (w803121 q.2 d (2 * (2 * q.1.2) * w026530 d))) q.1.1
        (2 * (2 * q.1.2) + 2 * (2 * q.1.2) * w026530 d + 2) :=
    w532436 (N := fun q : (ℕ × ℕ) × ℕ => q.1.1.factorial + 1)
      (F := fun q d => w044096 d q.2 (2 * q.2)
        (w684701 q.2 (w803121 q.2 d (2 * (2 * q.1.2) * w026530 d))) q.1.1
        (2 * (2 * q.1.2) + 2 * (2 * q.1.2) * w026530 d + 2))
      (w598181 (w661826 (Computable.fst.comp .fst)) (.const 1))
      w995190
  exact w532436 (N := fun p : ℕ × ℕ => p.1 + 1)
    (F := fun p n => (Finset.range (p.1.factorial + 1)).sup fun d =>
      w044096 d n (2 * n)
        (w684701 n (w803121 n d (2 * (2 * p.2) * w026530 d))) p.1
        (2 * (2 * p.2) + 2 * (2 * p.2) * w026530 d + 2))
    (w598181 .fst (.const 1)) w660186

theorem w692475 {B N : ℕ → ℕ → ℕ} (hB : Computable₂ B) (hN : Computable₂ N) :
    Computable₂ (w620422 B N) :=
  Primrec.nat_max.to_comp.comp hN
    (w598181 (w176814.comp .fst hB) (.const 1))

end w439130.v447140.v204334
