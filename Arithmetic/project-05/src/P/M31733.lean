module

public import P.M77324

@[expose] public section

namespace w387988.w703637

variable {α : Type} [Primcodable α]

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

private theorem w778678 {f : α → ℕ} (hf : Computable f) (c e : ℕ) :
    Computable fun a => c * f a + e :=
  w598181 (w914910 (Computable.const c) hf) (Computable.const e)

private theorem w810594 {d H : α → ℕ} (hd : Computable d) (hH : Computable H) :
    Computable fun a => w214784 (d a) (H a) :=
  show Computable fun a => ((2 * d a + 1) * ((d a + 1) * H a)) ^ (2 * d a + 1) from
    w889276
      (w914910 (w778678 hd 2 1) (w914910 (w778678 hd 1 1) hH
        |>.of_eq fun a => by rw [one_mul]))
      (w778678 hd 2 1)

private theorem w208500 {d H b : α → ℕ} (hd : Computable d) (hH : Computable H)
    (hb : Computable b) : Computable fun a => w429284 (d a) (H a) (b a) :=
  show Computable fun a => w214784 (d a) (H a) + 18 * (d a + 1) * (b a + 1) from
    w598181 (w810594 hd hH)
      (w914910 (w914910 (Computable.const 18)
        ((w778678 hd 1 1).of_eq fun a => by rw [one_mul]))
        ((w778678 hb 1 1).of_eq fun a => by rw [one_mul]))

private theorem w875894 {H : α → ℕ} (hH : Computable H) :
    Computable fun a => w363746 (H a) :=
  show Computable fun a => 2 * H a + 3 from w778678 hH 2 3

private theorem w837938 {e : α → ℕ} (he : Computable e) :
    Computable fun a => w998556 (e a) :=
  show Computable fun a => 4 * (e a + 1) from
    w914910 (Computable.const 4) ((w778678 he 1 1).of_eq fun a => by
      rw [one_mul])

private theorem w729651 {e b : α → ℕ} (he : Computable e) (hb : Computable b) :
    Computable fun a => w080018 (e a) (b a) :=
  show Computable fun a => 12 * (w998556 (e a) + 1) * (b a + 1) from
    w914910 (w914910 (Computable.const 12)
        ((w778678 (w837938 he) 1 1).of_eq fun a => by rw [one_mul]))
      ((w778678 hb 1 1).of_eq fun a => by rw [one_mul])

private theorem w557713 {d H J l : α → ℕ} (hd : Computable d)
    (hH : Computable H) (w513829 : Computable J) (hl : Computable l) :
    Computable fun a => w055550 (d a) (H a) (J a) (l a) :=
  show Computable fun a => ((d a + 1) * H a * (J a * l a + 1) ^ d a) ^ J a from
    w889276
      (w914910
        (w914910 ((w778678 hd 1 1).of_eq fun a => by rw [one_mul]) hH)
        (w889276 ((w778678 (w914910 w513829 hl) 1 1).of_eq fun a => by
          rw [one_mul]) hd))
      w513829

private theorem w921556 {K : ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun x : ℕ × ℕ × ℕ => K x.1 x.2.1 x.2.2) {d H J : α → ℕ}
    (hd : Computable d) (hH : Computable H) (w513829 : Computable J) :
    Computable fun a => w502540 K (d a) (H a) (J a) := by
  have hS := w557713 hd hH w513829 (w875894 hH)
  have w825365 : Computable fun a =>
      K (J a * d a) (w055550 (d a) (H a) (J a) (w363746 (H a))) 0 :=
    hK.comp (Computable.pair (w914910 w513829 hd) (Computable.pair hS (Computable.const 0)))
  exact w598181
    (w914910 (w914910 hS (w889276 (Computable.const 2)
      (w914910 w513829 hd))) w825365) hS

private theorem w080541 {d H e b : α → ℕ} (hd : Computable d)
    (hH : Computable H) (he : Computable e) (hb : Computable b) :
    Computable fun a => w457306 (d a) (H a) (e a) (b a) :=
  show Computable fun a => 12 * (b a + 1) *
      (w998556 (e a) * w363746 (H a) + d a * w080018 (e a) (b a)) +
        w429284 (d a) (H a) (b a) from
    w598181
      (w914910
        (w914910 (Computable.const 12)
          ((w778678 hb 1 1).of_eq fun a => by rw [one_mul]))
        (w598181 (w914910 (w837938 he) (w875894 hH))
          (w914910 hd (w729651 he hb))))
      (w208500 hd hH hb)

private theorem w434774 {K : ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun x : ℕ × ℕ × ℕ => K x.1 x.2.1 x.2.2) {d H e b : α → ℕ}
    (hd : Computable d) (hH : Computable H) (he : Computable e) (hb : Computable b) :
    Computable fun a => w186176 K (d a) (H a) (e a) (b a) :=
  show Computable fun a => w457306 (d a) (H a) (e a) (b a) ^ (e a + 1) +
      w080018 (e a) (b a) * w363746 (H a) +
      9 * w502540 K (d a) (H a) (w080018 (e a) (b a)) *
        w429284 (d a) (H a) (b a) ^ (4 * e a + 5) + 1 from
    w598181
      (w598181
        (w598181
          (w889276 (w080541 hd hH he hb)
            ((w778678 he 1 1).of_eq fun a => by rw [one_mul]))
          (w914910 (w729651 he hb) (w875894 hH)))
        (w914910
          (w914910 (Computable.const 9)
            (w921556 hK hd hH (w729651 he hb)))
          (w889276 (w208500 hd hH hb) (w778678 he 4 5))))
      (Computable.const 1)

private theorem w992576 {K : ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun x : ℕ × ℕ × ℕ => K x.1 x.2.1 x.2.2) {d H k e b : α → ℕ}
    (hd : Computable d) (hH : Computable H) (hk : Computable k) (he : Computable e)
    (hb : Computable b) :
    Computable fun a => w537312 K (d a) (H a) (k a) (e a) (b a) :=
  show Computable fun a => w186176 K (d a) (H a) (e a) (b a) +
      (3 * (b a + 1) * 4 ^ (k a * w429284 (d a) (H a) (b a))) ^ (e a + 1) from
    w598181 (w434774 hK hd hH he hb)
      (w889276
        (w914910
          (w914910 (Computable.const 3)
            ((w778678 hb 1 1).of_eq fun a => by rw [one_mul]))
          (w889276 (Computable.const 4)
            (w914910 hk (w208500 hd hH hb))))
        ((w778678 he 1 1).of_eq fun a => by rw [one_mul]))

private theorem w251579 {d H : α → ℕ} (hd : Computable d)
    (hH : Computable H) : Computable fun a => w493095 (d a) (H a) :=
  show Computable fun a => w214784 (d a) (H a) + 2 * d a + 2 from
    w598181 (w598181 (w810594 hd hH)
      (w914910 (Computable.const 2) hd)) (Computable.const 2)

theorem w345330 : w553778 := by
  intro K hK
  refine ⟨?_, ?_, ?_⟩
  · exact w992576 hK Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  · have hd : Computable fun x : ℕ × ℕ × ℕ => x.1 := Computable.fst
    have hH : Computable fun x : ℕ × ℕ × ℕ => x.2.1 := Computable.fst.comp Computable.snd
    have hk : Computable fun x : ℕ × ℕ × ℕ => x.2.2 := Computable.snd.comp Computable.snd
    exact w992576 hK hd hH hk (Computable.const 0)
      (w914910 (Computable.const 4) (w889276 (Computable.const 4)
        (w914910 hk (w251579 hd hH))))
  · exact w992576 hK (Computable.const 1) (Computable.const 1)
      (Computable.const 2) Computable.fst Computable.snd

end w387988.w703637
