module
public import P.M03602
public import P.M43900

@[expose] public section

noncomputable section

namespace w439130.w611278

open w310290 w839920

private theorem w751892 : Primrec w374183.w286634 :=
  Primrec.of_equiv (e := w374183.w286634)

private theorem w781801 : Primrec fun s : w374183 => (w374183.w286634 s).2.2 :=
  Primrec.snd.comp (Primrec.snd.comp w751892)

private theorem w002563 : Primrec w374183.w192970 :=
  (Primrec.fst.comp w751892).of_eq fun _ => rfl

private theorem w904876 : Primrec w374183.others :=
  (Primrec.fst.comp (Primrec.snd.comp w751892)).of_eq fun _ => rfl

private theorem w225356 : Primrec w374183.degree :=
  ((w049162 _ _ fun _ => rfl).comp (w665087.comp
    (w781801))).of_eq fun _ => rfl

private theorem w642051 : Primrec w374183.leading :=
  ((w049162 _ _ fun _ => rfl).comp (w665087.comp
    (w681641.comp (w781801)))).of_eq fun _ => rfl

private theorem w661384 : Primrec w374183.remainder :=
  ((w049162 _ _ fun _ => rfl).comp (w665087.comp
    (w681641.comp (w681641.comp
    (w781801))))).of_eq fun _ => rfl

private theorem w422481 : Primrec w374183.denominator :=
  ((w049162 _ _ fun _ => rfl).comp (w665087.comp
    (w681641.comp (w681641.comp (w681641.comp
    (w781801)))))).of_eq fun _ => rfl

private theorem w036292 : Primrec w374183.w686176 :=
  ((w049162 _ _ fun _ => rfl).comp (w665087.comp
    (w681641.comp (w681641.comp (w681641.comp
    (w681641.comp (w781801))))))).of_eq fun _ => rfl

private theorem w206089 : Primrec w374183.delta :=
  ((w049162 _ _ fun _ => rfl).comp (w665087.comp
    (w681641.comp (w681641.comp (w681641.comp
    (w681641.comp (w681641.comp
    (w781801)))))))).of_eq fun _ => rfl

private theorem w183612 : Primrec w374183.discriminant :=
  ((w049162 _ _ fun _ => rfl).comp (w665087.comp
    (w681641.comp (w681641.comp (w681641.comp
    (w681641.comp (w681641.comp (w681641.comp
    (w781801))))))))).of_eq fun _ => rfl

private theorem w293516 : Primrec w374183.w096180 :=
  ((w049162 _ _ fun _ => rfl).comp (w665087.comp
    (w681641.comp (w681641.comp (w681641.comp
    (w681641.comp (w681641.comp (w681641.comp
    (w681641.comp (w781801)))))))))).of_eq fun _ => rfl

private theorem w343666 : Primrec w374183.w000383 :=
  ((w049162 _ _ fun _ => rfl).comp (w665087.comp
    (w681641.comp (w681641.comp (w681641.comp
    (w681641.comp (w681641.comp (w681641.comp
    (w681641.comp (w681641.comp
    (w781801))))))))))).of_eq fun _ => rfl

private theorem w221930 : Primrec w374183.membership :=
  ((w049162 _ _ fun _ => rfl).comp (w665087.comp
    (w681641.comp (w681641.comp (w681641.comp
    (w681641.comp (w681641.comp (w681641.comp
    (w681641.comp (w681641.comp (w681641.comp
    (w781801)))))))))))).of_eq fun _ => rfl

private theorem w648750 : Primrec w374183.w192345 :=
  ((w049162 _ _ fun _ => rfl).comp (w665087.comp
    (w681641.comp (w681641.comp (w681641.comp
    (w681641.comp (w681641.comp (w681641.comp
    (w681641.comp (w681641.comp (w681641.comp
    (w681641.comp (w781801))))))))))))).of_eq fun _ => rfl

private theorem w502506 : Primrec w374183.cover :=
  ((w049162 _ _ fun _ => rfl).comp (w681641.comp
    (w681641.comp (w681641.comp (w681641.comp
    (w681641.comp (w681641.comp (w681641.comp
    (w681641.comp (w681641.comp (w681641.comp
    (w681641.comp (w781801))))))))))))).of_eq fun _ => rfl

private theorem w640028 (n : ℕ) (s : w374183) :
    s.w983068 n = fun i => !((n :: s.others).contains i) := by
  funext i
  by_cases hi : i = n <;> simp [w374183.w983068, hi]

private theorem w142079 (n : ℕ) (s : w374183) :
    (fun i => s.w983068 n i || i == n) =
      fun i => !((s.others.filter fun a => decide (¬ a = n)).contains i) := by
  funext i
  rw [Bool.eq_iff_iff]
  by_cases hi : i = n
  · subst hi
    simp [w374183.w983068]
  · simp [w374183.w983068, hi]

private theorem w653965 (h : w669227) {α : Type*} [Primcodable α]
    {N : α → ℕ} {S : α → w374183} {F : α → w310290} (hN : Computable N)
    (hS : Computable S) (hF : Computable F) :
    Computable fun a => w045376 (N a + 1) ((S a).w983068 (N a)) (F a) := by
  have hu := h.2.2.2.2.2.2.2.2.2.2.2.1
  refine (hu.comp ((Primrec.nat_add.to_comp.comp hN (Computable.const 1)).pair
    ((Primrec.list_cons.to_comp.comp hN
    (w904876.to_comp.comp hS)).pair hF))).of_eq fun a => ?_
  simp only [w640028]

private theorem w728997 (h : w669227) {α : Type*} [Primcodable α]
    {N : α → ℕ} {S : α → w374183} {F : α → w310290} (hN : Computable N)
    (hS : Computable S) (hF : Computable F) :
    Computable fun a => w045376 (N a + 1) (fun i => (S a).w983068 (N a) i || i == N a) (F a) := by
  have hu := h.2.2.2.2.2.2.2.2.2.2.2.1
  have w107372 : Computable fun a => (S a).others.filter fun b => decide (¬ b = N a) :=
    (PrimrecRel.listFilter Primrec.eq.not).to_comp.comp (w904876.to_comp.comp hS) hN
  refine (hu.comp ((Primrec.nat_add.to_comp.comp hN (Computable.const 1)).pair
    (w107372.pair hF))).of_eq fun a => ?_
  simp only [w142079]

private theorem w229944 (h : w669227) :
    Computable fun p : ℕ × w374183 => p.2.w381559 p.1 := by
  obtain ⟨w081924, -, hmul, w462571, -, w329077, -⟩ := h
  exact w081924.comp (hmul.comp (w642051.to_comp.comp Computable.snd)
    (w462571.comp (w329077.comp Computable.fst) (w225356.to_comp.comp Computable.snd)))
    (w661384.to_comp.comp Computable.snd)

private theorem w437812 (h : w669227) :
    Computable fun p : ℕ × w374183 => p.2.equations p.1 := by
  have hG := w229944 h
  obtain ⟨w081924, hneg, hmul, -, -, w329077, -⟩ := h
  have hg : Computable₂ fun (p : ℕ × w374183) (x : ℕ × w310290) =>
      v121055 (mul p.2.denominator (v910903 x.1)) x.2 :=
    w081924.comp (hmul.comp (w422481.to_comp.comp (Computable.snd.comp Computable.fst))
      (w329077.comp (Computable.fst.comp Computable.snd)))
      (hneg.comp (Computable.snd.comp Computable.snd))
  exact Primrec.list_cons.to_comp.comp hG (w189683
    (w674082.to_comp.comp (w904876.to_comp.comp Computable.snd)
      (w036292.to_comp.comp Computable.snd)) hg)

private theorem w988902 (h : w669227) :
    Computable fun x : ℕ × w374183 × List w310290 × List w310290 =>
      (x.2.1.w192970.length == x.1 && decide x.2.1.others.Nodup &&
        x.2.1.others.all (· < x.1) && decide (0 < x.2.1.degree) &&
        x.2.1.w686176.length == x.2.1.others.length &&
        w045376 (x.1 + 1) (x.2.1.w983068 x.1) x.2.1.leading &&
        w045376 (x.1 + 1) (fun i => x.2.1.w983068 x.1 i || i == x.1) x.2.1.remainder &&
        x.2.1.remainder.all (fun t => t.1.getD x.1 0 < x.2.1.degree) &&
        w045376 (x.1 + 1) (x.2.1.w983068 x.1) x.2.1.denominator &&
        x.2.1.w686176.all (w045376 (x.1 + 1) fun i => x.2.1.w983068 x.1 i || i == x.1) &&
        w045376 (x.1 + 1) (x.2.1.w983068 x.1) x.2.1.discriminant) := by
  have hn : Computable fun x : ℕ × w374183 × List w310290 × List w310290 => x.1 :=
    Computable.fst
  have hs : Computable fun x : ℕ × w374183 × List w310290 × List w310290 => x.2.1 :=
    Computable.fst.comp Computable.snd
  refine w324587 (w324587 (w324587 (w324587 (w324587
    (w324587 (w324587 (w324587 (w324587 (w324587 ?_ ?_) ?_) ?_)
      ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact Primrec.beq.to_comp.comp
      (Primrec.list_length.to_comp.comp (w002563.to_comp.comp hs)) hn
  · exact w750398.comp (w904876.to_comp.comp hs)
  · exact w403439
      (p := fun (x : ℕ × w374183 × List w310290 × List w310290) (i : ℕ) => decide (i < x.1))
      (w904876.to_comp.comp hs)
      (Primrec.nat_lt.decide.to_comp.comp Computable.snd (hn.comp Computable.fst))
  · exact Primrec.nat_lt.decide.to_comp.comp (Computable.const 0)
      (w225356.to_comp.comp hs)
  · exact Primrec.beq.to_comp.comp
      (Primrec.list_length.to_comp.comp (w036292.to_comp.comp hs))
      (Primrec.list_length.to_comp.comp (w904876.to_comp.comp hs))
  · exact w653965 h hn hs (w642051.to_comp.comp hs)
  · exact w728997 h hn hs (w661384.to_comp.comp hs)
  · exact w403439 (p := fun (x : ℕ × w374183 × List w310290 × List w310290)
        (t : List ℕ × ℤ) => decide (t.1.getD x.1 0 < x.2.1.degree))
      (w661384.to_comp.comp hs)
      (Primrec.nat_lt.decide.to_comp.comp ((Primrec.list_getD 0).to_comp.comp
        (Computable.fst.comp Computable.snd) (hn.comp Computable.fst))
        (w225356.to_comp.comp (hs.comp Computable.fst)))
  · exact w653965 h hn hs (w422481.to_comp.comp hs)
  · exact w403439 (w036292.to_comp.comp hs)
      (w728997 h (hn.comp Computable.fst) (hs.comp Computable.fst)
        Computable.snd)
  · exact w653965 h hn hs (w183612.to_comp.comp hs)

private theorem w699976 (h : w669227) :
    Computable fun x : ℕ × w374183 × List w310290 × List w310290 =>
      (w437927 (x.1 + 1) (add (mul x.2.1.w096180.1 (x.2.1.w381559 x.1))
          (mul x.2.1.w096180.2 (v282541 x.1 (x.2.1.w381559 x.1)))) x.2.1.discriminant &&
        w437927 (x.1 + 1) (mul x.2.1.leading x.2.1.w000383.1) x.2.1.delta &&
        w437927 (x.1 + 1) (mul x.2.1.denominator x.2.1.w000383.2.1) x.2.1.delta &&
        w437927 (x.1 + 1) (mul x.2.1.discriminant x.2.1.w000383.2.2.1) x.2.1.delta &&
        w437927 (x.1 + 1) (mul (mul (v282541 x.1 (x.2.1.w381559 x.1))
          (pow x.2.1.denominator x.2.1.others.length)) x.2.1.w000383.2.2.2) x.2.1.delta) := by
  have hn : Computable fun x : ℕ × w374183 × List w310290 × List w310290 => x.1 :=
    Computable.fst
  have hs : Computable fun x : ℕ × w374183 × List w310290 × List w310290 => x.2.1 :=
    Computable.fst.comp Computable.snd
  have hG := (w229944 h).comp (hn.pair hs)
  obtain ⟨w081924, -, hmul, w462571, -, -, hpd, -, -, -, heq, -⟩ := h
  have hm := Primrec.nat_add.to_comp.comp hn (Computable.const 1)
  have w055103 := w206089.to_comp.comp hs
  have hq := w343666.to_comp.comp hs
  have w382075 := hpd.comp hn hG
  refine w324587 (w324587 (w324587 (w324587 ?_ ?_) ?_) ?_) ?_
  · exact (heq.comp (hm.pair ((w081924.comp
      (hmul.comp (Computable.fst.comp (w293516.to_comp.comp hs)) hG)
      (hmul.comp (Computable.snd.comp (w293516.to_comp.comp hs)) w382075)).pair
      (w183612.to_comp.comp hs)))).of_eq fun _ => rfl
  · exact (heq.comp (hm.pair ((hmul.comp (w642051.to_comp.comp hs)
      (Computable.fst.comp hq)).pair w055103))).of_eq fun _ => rfl
  · exact (heq.comp (hm.pair ((hmul.comp (w422481.to_comp.comp hs)
      (Computable.fst.comp (Computable.snd.comp hq))).pair w055103))).of_eq fun _ => rfl
  · exact (heq.comp (hm.pair ((hmul.comp (w183612.to_comp.comp hs)
      (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp hq)))).pair w055103))).of_eq
      fun _ => rfl
  · exact (heq.comp (hm.pair ((hmul.comp (hmul.comp w382075
      (w462571.comp (w422481.to_comp.comp hs)
        (Primrec.list_length.to_comp.comp (w904876.to_comp.comp hs))))
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp hq)))).pair w055103))).of_eq
      fun _ => rfl

private theorem w801664 (h : w669227) :
    Computable fun x : ℕ × w374183 × List w310290 × List w310290 =>
      (x.2.1.membership.length == x.2.2.1.length &&
        ((x.2.2.1.map (trunc x.1)).zip x.2.1.membership).all (fun y =>
          y.2.length == (x.2.1.equations x.1).length &&
            w437927 (x.1 + 1) (mul x.2.1.delta y.1) (w004896 (y.2.zip (x.2.1.equations x.1))))) := by
  have hn : Computable fun x : ℕ × w374183 × List w310290 × List w310290 => x.1 :=
    Computable.fst
  have hs : Computable fun x : ℕ × w374183 × List w310290 × List w310290 => x.2.1 :=
    Computable.fst.comp Computable.snd
  have hρ : Computable fun x : ℕ × w374183 × List w310290 × List w310290 => x.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have heqs := (w437812 h).comp (hn.pair hs)
  obtain ⟨-, -, hmul, -, -, -, -, w592256, w217862, -, heq, -⟩ := h
  have w046262 : Computable₂ fun (x : ℕ × w374183 × List w310290 × List w310290)
      (p : w310290) => trunc x.1 p := by
    have hT := w592256.comp (hn.comp Computable.fst) Computable.snd
    exact hT
  have w428092 := w189683 hρ w046262
  have w817660 : Computable₂ fun (x : ℕ × w374183 × List w310290 × List w310290)
      (y : w310290 × List w310290) =>
      (y.2.length == (x.2.1.equations x.1).length &&
        w437927 (x.1 + 1) (mul x.2.1.delta y.1) (w004896 (y.2.zip (x.2.1.equations x.1)))) := by
    have hT := w324587 (Primrec.beq.to_comp.comp
        (Primrec.list_length.to_comp.comp (Computable.snd.comp Computable.snd))
        (Primrec.list_length.to_comp.comp (heqs.comp Computable.fst)))
      (heq.comp ((Primrec.nat_add.to_comp.comp (hn.comp Computable.fst) (Computable.const 1)).pair
        ((hmul.comp (w206089.to_comp.comp (hs.comp Computable.fst))
          (Computable.fst.comp Computable.snd)).pair
        (w217862.comp (w674082.to_comp.comp (Computable.snd.comp Computable.snd)
          (heqs.comp Computable.fst))))))
    exact hT
  refine w324587 ?_ ?_
  · exact (Primrec.beq.to_comp.comp
      (Primrec.list_length.to_comp.comp (w221930.to_comp.comp hs))
      (Primrec.list_length.to_comp.comp hρ)).of_eq fun _ => rfl
  · exact (w403439
      (w674082.to_comp.comp w428092 (w221930.to_comp.comp hs)) w817660).of_eq
      fun _ => rfl

private theorem w678727 (h : w669227) :
    Computable fun x : ℕ × w374183 × List w310290 × List w310290 =>
      (x.2.1.cover.length == (x.2.1.equations x.1).length &&
        ((x.2.1.equations x.1).zip x.2.1.cover).all (fun y =>
          y.2.1.length == x.2.2.1.length && y.2.2.length == x.2.2.2.length &&
            w437927 x.1 (mul (pow (w352812 x.1 x.2.1.w192970 x.2.1.delta) x.2.1.w192345)
                    (pow (w352812 x.1 x.2.1.w192970 y.1) x.2.1.w192345))
              (add (w004896 (y.2.1.zip x.2.2.1)) (w004896 (y.2.2.zip x.2.2.2))))) := by
  have hn : Computable fun x : ℕ × w374183 × List w310290 × List w310290 => x.1 :=
    Computable.fst
  have hs : Computable fun x : ℕ × w374183 × List w310290 × List w310290 => x.2.1 :=
    Computable.fst.comp Computable.snd
  have hρ : Computable fun x : ℕ × w374183 × List w310290 × List w310290 => x.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have he : Computable fun x : ℕ × w374183 × List w310290 × List w310290 => x.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have heqs := (w437812 h).comp (hn.pair hs)
  obtain ⟨w081924, -, hmul, w462571, -, -, -, -, w217862, hsub, heq, -⟩ := h
  have hx : Computable fun q : (ℕ × w374183 × List w310290 × List w310290) ×
      (w310290 × (List w310290 × List w310290)) => q.1 := Computable.fst
  have hy : Computable fun q : (ℕ × w374183 × List w310290 × List w310290) ×
      (w310290 × (List w310290 × List w310290)) => q.2 := Computable.snd
  have w345838 : ∀ {F : (ℕ × w374183 × List w310290 × List w310290) ×
      (w310290 × (List w310290 × List w310290)) → w310290}, Computable F →
      Computable fun q => w352812 q.1.1 q.1.2.1.w192970 (F q) := fun hF =>
    (hsub.comp ((hn.comp hx).pair ((w002563.to_comp.comp (hs.comp hx)).pair hF))).of_eq
      fun _ => rfl
  have hce := w648750.to_comp.comp (hs.comp hx)
  have w817660 : Computable₂ fun (x : ℕ × w374183 × List w310290 × List w310290)
      (y : w310290 × (List w310290 × List w310290)) =>
      (y.2.1.length == x.2.2.1.length && y.2.2.length == x.2.2.2.length &&
        w437927 x.1 (mul (pow (w352812 x.1 x.2.1.w192970 x.2.1.delta) x.2.1.w192345)
                (pow (w352812 x.1 x.2.1.w192970 y.1) x.2.1.w192345))
          (add (w004896 (y.2.1.zip x.2.2.1)) (w004896 (y.2.2.zip x.2.2.2)))) := by
    have hT := w324587 (w324587
      (Primrec.beq.to_comp.comp
        (Primrec.list_length.to_comp.comp (Computable.fst.comp (Computable.snd.comp hy)))
        (Primrec.list_length.to_comp.comp (hρ.comp hx)))
      (Primrec.beq.to_comp.comp
        (Primrec.list_length.to_comp.comp (Computable.snd.comp (Computable.snd.comp hy)))
        (Primrec.list_length.to_comp.comp (he.comp hx))))
      (heq.comp ((hn.comp hx).pair ((hmul.comp
          (w462571.comp (w345838 (w206089.to_comp.comp (hs.comp hx))) hce)
          (w462571.comp (w345838 (Computable.fst.comp hy)) hce)).pair
        (w081924.comp
          (w217862.comp (w674082.to_comp.comp (Computable.fst.comp (Computable.snd.comp hy))
            (hρ.comp hx)))
          (w217862.comp (w674082.to_comp.comp (Computable.snd.comp (Computable.snd.comp hy))
            (he.comp hx)))))))
    exact hT
  refine w324587 ?_ ?_
  · exact (Primrec.beq.to_comp.comp
      (Primrec.list_length.to_comp.comp (w502506.to_comp.comp hs))
      (Primrec.list_length.to_comp.comp heqs)).of_eq fun _ => rfl
  · exact (w403439
      (w674082.to_comp.comp heqs (w502506.to_comp.comp hs)) w817660).of_eq
      fun _ => rfl

private theorem w416627 (h : w669227) :
    Computable fun x : ℕ × w374183 × List w310290 × List w310290 =>
      x.2.1.check x.1 x.2.2.1 x.2.2.2 := by
  have hA := w988902 h
  have hB := w699976 h
  have hC := w801664 h
  have hD := w678727 h
  refine (w324587 (w324587 (w324587 hA hB) hC) hD).of_eq fun x => ?_
  simp only [w374183.check, Bool.and_assoc]

private theorem w237688 (h : w669227) :
    Computable fun p : ℕ × w374183 => p.2.size p.1 := by
  have heqs := w437812 h
  have hsize := h.2.2.2.2.2.2.2.2.2.2.2.2
  have hl := w263229 (w189683 (g := fun (_ : ℕ × w374183) (z : ℤ) =>
    z.natAbs) (w002563.to_comp.comp Computable.snd)
    (w588433.to_comp.comp Computable.snd))
  have hp := w263229 (w189683
    (g := fun (p : ℕ × w374183) (q : w310290) => w310290.size (p.1 + 1) q)
    (Primrec.list_cons.to_comp.comp (w206089.to_comp.comp Computable.snd) heqs)
    (hsize.comp (Primrec.nat_add.to_comp.comp (Computable.fst.comp Computable.fst)
      (Computable.const 1)) Computable.snd))
  exact Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp Computable.fst (Computable.const 1)) hl) hp

theorem w954081 : w268740 := by
  intro h
  have w799918 := w416627 h
  have w361782 := w237688 h
  obtain ⟨w081924, -, -, -, hconst, -, -, -, w217862, hsub, heq, -⟩ := h
  refine ⟨?_, ?_⟩
  · simp only [w683990]
    have hn : Computable fun y : ℕ × List w310290 × w364740 => y.1 := Computable.fst
    have hρ : Computable fun y : ℕ × List w310290 × w364740 => y.2.1 :=
      Computable.fst.comp Computable.snd
    have hS : Computable fun y : ℕ × List w310290 × w364740 => y.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have hA : Computable fun y : ℕ × List w310290 × w364740 => y.2.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
    have hB : Computable fun y : ℕ × List w310290 × w364740 => y.2.2.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
        Computable.snd)))
    have hz : Computable fun y : ℕ × List w310290 × w364740 => y.2.2.2.2.2 :=
      Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
        Computable.snd)))
    have hg : Computable₂ fun (y : ℕ × List w310290 × w364740) (s : w374183) =>
        s.w478615 y.1 := by
      have hT := hsub.comp ((hn.comp Computable.fst).pair
        ((w002563.to_comp.comp Computable.snd).pair
          (w206089.to_comp.comp Computable.snd)))
      exact hT
    have w450383 := w189683 hS hg
    have w817660 : Computable₂ fun (y : ℕ × List w310290 × w364740) (t : ℕ) =>
        (y.2.2.1.getD t default).check y.1 y.2.1
          ((y.2.2.1.map (w374183.w478615 y.1)).take t) := by
      have hT := w799918.comp ((hn.comp Computable.fst).pair
        (((Primrec.list_getD default).to_comp.comp (hS.comp Computable.fst) Computable.snd).pair
          ((hρ.comp Computable.fst).pair
            (Primrec.list_take.to_comp.comp Computable.snd (w450383.comp Computable.fst)))))
      exact hT
    refine w324587 (w324587 (w324587 (w324587 ?_ ?_) ?_) ?_) ?_
    · exact (Primrec.not.to_comp.comp (Primrec.beq.to_comp.comp hz (Computable.const 0))).of_eq
        fun _ => rfl
    · exact (Primrec.beq.to_comp.comp (Primrec.list_length.to_comp.comp hA)
        (Primrec.list_length.to_comp.comp hρ)).of_eq fun _ => rfl
    · exact (Primrec.beq.to_comp.comp (Primrec.list_length.to_comp.comp hB)
        (Primrec.list_length.to_comp.comp hS)).of_eq fun _ => rfl
    · exact (heq.comp (hn.pair ((w081924.comp (w217862.comp (w674082.to_comp.comp hA hρ))
        (w217862.comp (w674082.to_comp.comp hB w450383))).pair (hconst.comp hz)))).of_eq
        fun _ => rfl
    · exact (w403439 (Primrec.list_range.to_comp.comp
        (Primrec.list_length.to_comp.comp hS)) w817660).of_eq fun _ => rfl
  · have hS : Computable fun y : ℕ × w364740 => y.2.1 := Computable.fst.comp Computable.snd
    have hg : Computable₂ fun (y : ℕ × w364740) (s : w374183) => s.size y.1 := by
      have hp : Computable fun p : (ℕ × w364740) × w374183 => (p.1.1, p.2) :=
        (Computable.fst.comp Computable.fst).pair Computable.snd
      have hT := w361782.comp hp
      exact hT
    have hsum := w263229 (w189683 hS hg)
    exact (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp hsum Computable.fst)
      (Computable.const 1)).of_eq fun y => rfl

end w439130.w611278
