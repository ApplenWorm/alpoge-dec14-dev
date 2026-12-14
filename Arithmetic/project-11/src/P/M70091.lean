import P.M07678
import P.M19983
section

noncomputable section
namespace w403962.w560503
open w439130 w439130.v447140.v804606
section Calculus
variable {α : Type} [Primcodable α]

theorem v425271 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

theorem v852821 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a / g a :=
  Primrec.nat_div.to_comp.comp hf hg

theorem w576139 (n : ℕ) :
    n.factorial = Nat.rec (motive := fun _ => ℕ) 1 (fun y IH => (y + 1) * IH) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ih]

theorem w970657 {f : α → ℕ} (hf : Computable f) : Computable fun a => (f a).factorial :=
  (Computable.nat_rec (σ := ℕ) (h := fun _ p => (p.1 + 1) * p.2) hf (Computable.const 1)
    (w040872 (w947723 (Computable.fst.comp Computable.snd) (w004186 1))
      (Computable.snd.comp Computable.snd)).to₂).of_eq fun a => (w576139 (f a)).symm

theorem w696124 (F : ℕ → ℕ) (m : ℕ) :
    ∑ k ∈ Finset.range m, F k = Nat.rec (motive := fun _ => ℕ) 0 (fun y IH => IH + F y) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]

theorem w847151 {m : α → ℕ} {F : α → ℕ → ℕ} (hm : Computable m) (hF : Computable₂ F) :
    Computable fun a => ∑ k ∈ Finset.range (m a), F a k :=
  (Computable.nat_rec (σ := ℕ) (h := fun a p => p.2 + F a p.1) hm (Computable.const 0)
    (w947723 (Computable.snd.comp Computable.snd)
      (hF.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂).of_eq
    fun a => (w696124 (F a) (m a)).symm

theorem w529070 {C : ℕ → ℕ → ℕ → ℕ} (hC : Computable fun p : ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2)
    {a b c : α → ℕ} (ha : Computable a) (hb : Computable b) (hc : Computable c) :
    Computable fun x => C (a x) (b x) (c x) :=
  hC.comp (ha.pair (hb.pair hc))

theorem w104426 {C : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Computable fun p : ℕ × ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2.1 p.2.2.2)
    {a b c e : α → ℕ} (ha : Computable a) (hb : Computable b) (hc : Computable c)
    (he : Computable e) : Computable fun x => C (a x) (b x) (c x) (e x) :=
  hC.comp (ha.pair (hb.pair (hc.pair he)))

theorem w720483 {C : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    {a b c e f : α → ℕ} (ha : Computable a) (hb : Computable b) (hc : Computable c)
    (he : Computable e) (hf : Computable f) : Computable fun x => C (a x) (b x) (c x) (e x) (f x) :=
  hC.comp (ha.pair (hb.pair (hc.pair (he.pair hf))))

end Calculus

variable {w939421 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ w075691 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {w694788 w716134 : ℕ → ℕ}

theorem w106644 {α : Type} [Primcodable α]
    (w184933 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => w939421 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (h₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (w987179 : Computable fun p : ℕ × ℕ × ℕ => w075691 p.1 p.2.1 p.2.2)
    {n R d s u : α → ℕ} (hn : Computable n) (hR : Computable R) (hd : Computable d)
    (hs : Computable s) (hu : Computable u) :
    Computable fun a => w235643 w939421 C₃ w075691 (n a) (R a) (d a) (s a) (u a) := by
  have hsum : Computable fun a => ∑ k ∈ Finset.range (n a),
      w939421 ((n a).choose k) (R a ^ n a) (d a) (2 * (n a + R a + 1) * (s a + 1) - 1) (u a) := by
    have hF : Computable fun p : α × ℕ =>
        w939421 ((n p.1).factorial / (p.2.factorial * (n p.1 - p.2).factorial)) (R p.1 ^ n p.1) (d p.1)
          (2 * (n p.1 + R p.1 + 1) * (s p.1 + 1) - 1) (u p.1) :=
      w720483 w184933
        (v852821 (w970657 (hn.comp Computable.fst))
          (w040872 (w970657 Computable.snd)
            (w970657 (v425271 (hn.comp Computable.fst) Computable.snd))))
        (v100079 (hR.comp Computable.fst) (hn.comp Computable.fst)) (hd.comp Computable.fst)
        (v425271 (w040872 (w040872 (w004186 2) (w947723 (w947723 (hn.comp Computable.fst) (hR.comp
            Computable.fst))
          (w004186 1))) (w947723 (hs.comp Computable.fst) (w004186 1))) (w004186 1))
        (hu.comp Computable.fst)
    refine (w847151 (F := fun a k => w939421 ((n a).factorial / (k.factorial * (n a - k).factorial))
      (R a ^ n a) (d a) (2 * (n a + R a + 1) * (s a + 1) - 1) (u a)) hn hF).of_eq fun a => ?_
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Nat.choose_eq_factorial_div_factorial (Nat.le_of_lt (Finset.mem_range.1 hk))]
  unfold w235643
  exact w040872 (w040872 (w040872 (w040872 (w040872 (w947723 (w947723 (w529070 h₃ hn hR hd) (w529070 w987179 hn hR hd))
    (w004186 1)) (v100079 (w947723 (w947723 hn hR) (w004186 2)) (w004186 2))) (w947723 hd (w004186 1)))
    (w947723 (w970657 hn) (w004186 1))) (w947723 hs (w004186 1))) (w947723 (w004186 1) hsum)

theorem w552764 {α : Type} [Primcodable α]
    (w184933 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => w939421 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (h₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (w987179 : Computable fun p : ℕ × ℕ × ℕ => w075691 p.1 p.2.1 p.2.2)
    (h₇ : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (w202059 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (w448209 : Computable w694788)
    {n R d t : α → ℕ} (hn : Computable n) (hR : Computable R) (hd : Computable d)
    (ht : Computable t) :
    Computable fun a => w543805 w939421 C₃ w075691 C₇ Cₛ w694788 (n a) (R a) (d a) (t a) := by
  unfold w543805 w414760
  have hG := w106644 w184933 h₃ w987179 hn hR hd
    (v425271 (w040872 (v100079 hn (w004186 2)) (w947723 ht (w004186 1))) (w004186 1))
    (v425271 (w040872 (w040872 (w040872 (w040872 (w004186 2) (v100079 hR hn)) (v100079 hn (w004186 2)))
      (w947723 (w947723 hn hR) (w004186 1))) (w947723 ht (w004186 1))) (w004186 1))
  exact w947723
    (w040872 (w040872 (w040872 (w040872 (w004186 8) (v100079 hn (w004186 2))) (w947723 ht (w004186 1)))
      (w040872 (w040872 (w040872 (w040872 (w947723 (w947723 (w947723 (w529070 h₃ hn hR hd) (w529070 h₇ hn hR hd))
        (w448209.comp hd)) (w004186 1)) (w947723 (w529070 w202059 hn hR hd) (w004186 1)))
        (w947723 (w947723 hn hR) (w004186 1))) (w947723 hd (w004186 1))) (w947723 (v100079 hR hn) (w004186 1))))
      (w947723 hG (w004186 1)))
    (w040872 (w040872 (v100079 (w004186 4) hn) hn) (w947723 (w947723 (w040872 (w004186 2) (w529070 w202059 hn hR hd)) hn)
        (w004186 1)))

theorem w536377 {α : Type} [Primcodable α]
    (w184933 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => w939421 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (h₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (w987179 : Computable fun p : ℕ × ℕ × ℕ => w075691 p.1 p.2.1 p.2.2)
    (h₇ : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (w202059 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (w448209 : Computable w694788)
    (w856328 : Computable w716134) {n R d t : α → ℕ} (hn : Computable n) (hR : Computable R)
    (hd : Computable d) (ht : Computable t) :
    Computable fun a => w071847 w939421 C₃ w075691 C₇ Cₛ w694788 w716134 (n a) (R a) (d a) (t a) := by
  unfold w071847 w255117
  have hsum : Computable fun a => ∑ e ∈ Finset.range ((d a).factorial + 1),
      w543805 w939421 C₃ w075691 C₇ Cₛ w694788 (n a) (R a * e) e (t a) := by
    have hF : Computable fun p : α × ℕ => w543805 w939421 C₃ w075691 C₇ Cₛ w694788 (n p.1) (R p.1 * p.2) p.2 (t p.1) :=
      w552764 w184933 h₃ w987179 h₇ w202059 w448209 (hn.comp Computable.fst)
        (w040872 (hR.comp Computable.fst) Computable.snd) Computable.snd (ht.comp Computable.fst)
    exact w847151 (F := fun a e => w543805 w939421 C₃ w075691 C₇ Cₛ w694788 (n a) (R a * e) e (t a))
      (w947723 (w970657 hd) (w004186 1)) hF
  exact w947723 (w947723 (w040872 (w040872 (w970657 hd) (w947723 (w856328.comp hd) (w004186 1))) hsum)
    (w970657 hd)) (w004186 1)

theorem w640312
    (w063597 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => w939421 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (w425468 : Computable fun p : ℕ × ℕ × ℕ => w075691 p.1 p.2.1 p.2.2)
    (w114470 : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (w194220 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (w505693 : Computable w694788)
    (hH : w155753 w939421) (w060308 : w148568) (w825991 : w346304) (h₁ :
        w040129) (h₃ : w750765 C₃)
    (h₄ : w425427 w075691) (hCB : w641208) (w696391 : w939032) (w641463 :
        w589174)
    (w676292 : w284861) (h₇ : w191038 C₇) (w051453 : w193761) (hN :
        w306568) (hS : w159629 Cₛ)
    (hP : w858582 w694788) : w244157 :=
  ⟨fun p => w543805 w939421 C₃ w075691 C₇ Cₛ w694788 p.1 p.2.1 p.2.2.1 p.2.2.2,
    w552764 w063597 c₃ w425468 w114470 w194220 w505693 Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)),
    w502117 hH w060308 w825991 h₁ h₃ h₄ hCB w696391 w641463 w676292 h₇ w051453 hN hS hP⟩

theorem w841985
    (w063597 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => w939421 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (w425468 : Computable fun p : ℕ × ℕ × ℕ => w075691 p.1 p.2.1 p.2.2)
    (w114470 : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (w194220 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (w505693 : Computable w694788)
    (w213022 : Computable w716134)
    (hH : w155753 w939421) (w060308 : w148568) (w825991 : w346304) (h₁ :
        w040129) (h₃ : w750765 C₃)
    (h₄ : w425427 w075691) (hCB : w641208) (w696391 : w939032) (w641463 :
        w589174)
    (w676292 : w284861) (h₇ : w191038 C₇) (w051453 : w193761) (hN :
        w306568) (hS : w159629 Cₛ)
    (hP : w858582 w694788) (hQ : w844842) (hG : w944903 w716134) (hB :
        w061974)
    (hGH : w995126) (hT : w055654) : w780551 :=
  ⟨fun p => w071847 w939421 C₃ w075691 C₇ Cₛ w694788 w716134 p.1 p.2.1 p.2.2.1 p.2.2.2,
    w536377 w063597 c₃ w425468 w114470 w194220 w505693 w213022 Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)),
    w963973 hH w060308 w825991 h₁ h₃ h₄ hCB w696391 w641463 w676292 h₇ w051453 hN hS hP hQ hG hB hGH hT⟩

end w403962.w560503
