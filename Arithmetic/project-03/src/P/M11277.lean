module
public import P.M26121

@[expose] public section

namespace w439130.v447140.v804606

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

private theorem w552108 {A : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2.1 q.2.2.2)
    {f₁ f₂ f₃ f₄ : α → ℕ} (h₁ : Computable f₁) (h₂ : Computable f₂)
    (h₃ : Computable f₃) (h₄ : Computable f₄) :
    Computable fun a => A (f₁ a) (f₂ a) (f₃ a) (f₄ a) :=
  hA.comp (h₁.pair (h₂.pair (h₃.pair h₄)))

private theorem w557085 {C : ℕ → ℕ → ℕ}
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2)
    {f₁ f₂ : α → ℕ} (h₁ : Computable f₁) (h₂ : Computable f₂) :
    Computable fun a => C (f₁ a) (f₂ a) :=
  hC.comp (h₁.pair h₂)

private theorem w956480 {d h : α → ℕ} (hd : Computable d)
    (hh : Computable h) :
    Computable fun a => w230892 (d a) (h a) := by
  unfold w230892
  exact w914910 (.const 2) (w889276 (.const 3)
    (w914910 hd (w598181 (w914910 (.const 4) hh) (.const 1))))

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

private theorem w333468 {k H : α → ℕ} (hk : Computable k)
    (hH : Computable H) :
    Computable fun a => w352530 (k a) (H a) := by
  unfold w352530
  exact w914910 (w914910 (.const 8) (w889276 hk (.const 3)))
    (w598181 hH (.const 1))

private theorem w833119 {k H d : α → ℕ} (hk : Computable k) (hH : Computable H)
    (hd : Computable d) : Computable fun a => w684830 (k a) (H a) (d a) := by
  have h₁ := w333468 hk hH
  have h₂ := w980719 hd
  unfold w684830
  exact w914910 hk (w598181 (w598181 h₁ (w914910 h₂ hH)) (.const 1))

private theorem w942973 {n d h : α → ℕ} (hn : Computable n) (hd : Computable d)
    (hh : Computable h) : Computable fun a => w748694 (n a) (d a) (h a) := by
  have hL := w980719 hd
  have hν : Computable fun a => 2 * h a * w026530 (d a) :=
    w914910 (w914910 (.const 2) hh) hL
  have hc : Computable fun a => 2 * h a + 2 * h a * w026530 (d a) + 2 :=
    w598181 (w598181 (w914910 (.const 2) hh) hν) (.const 2)
  have hδ := w208849 hd hn (w914910 (.const 2) hn)
    (w178273 hn (w042187 hn hd hν)) hc
  have hk : Computable fun a => 2 * n a * 3 ^ (d a * (2 * h a + 2 * h a * w026530 (d a) + 2)) *
      w055708 (d a) (n a) (2 * n a)
        (w684701 (n a) (w803121 (n a) (d a) (2 * h a * w026530 (d a))))
        (2 * h a + 2 * h a * w026530 (d a) + 2) + 1 :=
    w598181 (w914910 (w914910 (w914910 (.const 2) hn)
      (w889276 (.const 3) (w914910 hd hc))) hδ) (.const 1)
  have hR := w335458 hn hk
  have hW := w682738 hn hk (w889276 (.const 3)
    (w914910 hd (w598181 (w914910 (w914910 hn hR) hν)
      (.const 1))))
  unfold w748694
  exact w914910 (w914910 (.const 2) hL) (w598181 hW (.const 2))

private theorem w641108 {A : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2.1 q.2.2.2)
    {n d h D : α → ℕ} (hn : Computable n) (hd : Computable d) (hh : Computable h)
    (hD : Computable D) : Computable fun a => w493020 A (n a) (d a) (h a) (D a) := by
  have hG := w956480 hd hh
  have hsup : Computable fun a => (Finset.range (n a + 1)).sup
      (fun n' => A n' 0 (d a) (2 * w230892 (d a) (h a) * n a * h a)) := by
    refine w532436 (w598181 hn (.const 1)) ?_
    have hn' : Computable fun p : α × ℕ => n p.1 := hn.comp .fst
    have hd' : Computable fun p : α × ℕ => d p.1 := hd.comp .fst
    have hh' : Computable fun p : α × ℕ => h p.1 := hh.comp .fst
    have hG' : Computable fun p : α × ℕ => w230892 (d p.1) (h p.1) := hG.comp .fst
    exact w552108 hA .snd (.const 0) hd'
      (w914910 (w914910 (w914910 (.const 2) hG') hn') hh')
  unfold w493020
  exact w598181 (w598181 (w914910 hsup (w598181 (w598181
    (.const 1) (w914910 (w914910 (.const 2) hn) hh)) hD))
    (w914910 (w914910 (.const 2) hG)
      (w598181 hn (w914910 (w914910 (.const 2) hd) hh))))
    (.const 1)

private theorem w900582
    {A : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) {k H : α → ℕ} (hk : Computable k)
    (hH : Computable H) :
    Computable fun p : (α × ℕ) × ℕ => w493020 A p.2 p.1.2
      (w684830 (k p.1.1) (H p.1.1) p.1.2) (C (k p.1.1) p.1.2 * (1 + k p.1.1 * H p.1.1)) := by
  have hk' : Computable fun p : (α × ℕ) × ℕ => k p.1.1 :=
    hk.comp (Computable.fst.comp .fst)
  have w837062 : Computable fun p : (α × ℕ) × ℕ => H p.1.1 :=
    hH.comp (Computable.fst.comp .fst)
  have hd : Computable fun p : (α × ℕ) × ℕ => p.1.2 := Computable.snd.comp .fst
  exact w641108 hA .snd hd (w833119 hk' w837062 hd)
    (w914910 (w557085 hC hk' hd)
      (w598181 (.const 1) (w914910 hk' w837062)))

private theorem w588774
    {A : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) {k H : α → ℕ} (hk : Computable k)
    (hH : Computable H) : Computable fun a => w707927 A C (k a) (H a) := by
  have w542889 : Computable fun p : α × ℕ => w026530 p.2 *
      ((Finset.range (k p.1 + 1)).sup (fun n => w493020 A n p.2
        (w684830 (k p.1) (H p.1) p.2) (C (k p.1) p.2 * (1 + k p.1 * H p.1))) + 1) :=
    w914910 (w980719 .snd)
      (w598181 (w532436 (w598181 (hk.comp .fst)
        (.const 1)) (w900582 hA hC hk hH)) (.const 1))
  unfold w707927
  exact w532436 (w598181 (w661826 hk) (.const 1)) w542889

private theorem w684036
    {A : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) {k H : α → ℕ} (hk : Computable k)
    (hH : Computable H) : Computable fun a => w114975 A C (k a) (H a) := by
  have w220495 : Computable fun p : (α × ℕ) × ℕ => w493020 A p.2 p.1.2
      (w684830 (k p.1.1) (H p.1.1) p.1.2) (C (k p.1.1) p.1.2 * (1 + k p.1.1 * H p.1.1)) +
      w748694 p.2 p.1.2 (w684830 (k p.1.1) (H p.1.1) p.1.2) := by
    have hk' : Computable fun p : (α × ℕ) × ℕ => k p.1.1 :=
      hk.comp (Computable.fst.comp .fst)
    have w837062 : Computable fun p : (α × ℕ) × ℕ => H p.1.1 :=
      hH.comp (Computable.fst.comp .fst)
    have hd : Computable fun p : (α × ℕ) × ℕ => p.1.2 := Computable.snd.comp .fst
    exact w598181 (w900582 hA hC hk hH)
      (w942973 .snd hd (w833119 hk' w837062 hd))
  have w542889 : Computable fun p : α × ℕ => w026530 p.2 *
      ((Finset.range (k p.1 + 1)).sup (fun n => w493020 A n p.2
        (w684830 (k p.1) (H p.1) p.2) (C (k p.1) p.2 * (1 + k p.1 * H p.1)) +
        w748694 n p.2 (w684830 (k p.1) (H p.1) p.2)) + 1) :=
    w914910 (w980719 .snd)
      (w598181 (w532436 (w598181 (hk.comp .fst)
        (.const 1)) w220495) (.const 1))
  unfold w114975
  exact w532436 (w598181 (w661826 hk) (.const 1)) w542889

theorem w277700 : w015580 := by
  intro A C hA hC
  have hA' := hA.of_eq fun q : ℕ × ℕ × ℕ × ℕ =>
    show A q = A (q.1, q.2.1, q.2.2.1, q.2.2.2) from rfl
  have hC' := hC.of_eq fun q : ℕ × ℕ => show C q = C (q.1, q.2) from rfl
  exact ⟨w588774 (A := fun n e d t => A (n, e, d, t))
      (C := fun n d => C (n, d)) hA' hC' .fst .snd,
    w684036 (A := fun n e d t => A (n, e, d, t))
      (C := fun n d => C (n, d)) hA' hC' .fst .snd⟩

end w439130.v447140.v804606
