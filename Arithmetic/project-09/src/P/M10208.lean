import P.M98992

noncomputable section

namespace w439130.w824234.w725926

open V.w052580

abbrev v167553 : Type := (ℕ × List ℕ) × w838412

theorem w681469 : Primrec fun a : v167553 => a.1.1 := Primrec.fst.comp Primrec.fst

theorem w863091 : Primrec fun a : v167553 => a.1.2 := Primrec.snd.comp Primrec.fst

theorem w379742 (w344057 : w032250) : v425721 fun (p : v167553 × ℕ) x => v918387 p.1.1.2 x p.2 :=
  w881087 w344057 w863091

theorem w702221 (w344057 : w032250) : v425721 fun (a : v167553) x => a.2.1.val (v918387 a.1.2 x) :=
  w344057.val (Primrec.fst.comp Primrec.snd).to_comp (w379742 w344057)

theorem w804957 (w344057 : w032250) : v425721 fun (p : v167553 × ℕ) x => p.1.2.v724479 p.1.1.1 p.1.1.2 x p.2 := by
  have h1 : v425721 fun (p : v167553 × ℕ) (x : ℕ → ℂ) => 1 / p.1.2.1.val (v918387 p.1.1.2 x) :=
    w087431 (w344057.div (w344057.int (Computable.const 1)) (w560296 w344057 (w702221 w344057) Primrec.fst)) fun _ _ => by simp
  have h2 : v425721 fun (p : (v167553 × ℕ) × ℕ) x => v918387 (List.range p.1.1.1.1) x p.2 :=
    w881087 w344057 (Primrec.list_range.comp (w681469.comp Primrec.fst))
  have hc : Primrec fun p : v167553 × ℕ => p.1.2.2.1.getD p.2 [] :=
    (Primrec.list_getD []).comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))) Primrec.snd
  exact w087431 (w344057.val hc.to_comp (w344057.cons h1 h2)) fun _ _ => rfl

theorem w909301 (cl : w323431) (w344057 : w032250) : v425721 fun (p : v167553 × ℕ × ℕ) x => p.1.2.v739766 p.1.1.1 p.1.1.2 x p.2.1 p.2.2 := by
  have w573381 : v425721 fun (q : (v167553 × ℕ × ℕ) × ℕ) x =>
      v189870 (q.1.1.2.v724479 q.1.1.1.1 q.1.1.1.2 x q.1.2.2) (fun i => v918387 q.1.1.1.2 x i) q.2 :=
    w344057.cons (w560296 w344057 (w804957 w344057) (Primrec.fst.pair (Primrec.snd.comp Primrec.snd)))
      (w560296 w344057 (w379742 w344057) ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
  have he : Primrec fun p : v167553 × ℕ × ℕ => p.1.2.2.2.1.getD p.2.2 [] :=
    (Primrec.list_getD []).comp
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
      (Primrec.snd.comp Primrec.snd)
  have d1 := cl.deriv.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)).to_comp he.to_comp
  have d0 := cl.deriv.comp (Computable.const 0) he.to_comp
  exact w087431 (w344057.sub (w344057.int (Computable.const 0)) (w344057.div (w344057.val d1 w573381) (w344057.val d0 w573381)))
    fun _ _ => by rw [Int.cast_zero]; rfl

theorem w959540 (w344057 : w032250) : v425721 fun (p : v167553 × ℕ) x => p.1.2.v489398 p.1.1.1 p.1.1.2 x p.2 := by
  have hj : v425721 fun (q : (v167553 × ℕ) × ℕ) x => q.1.1.2.v724479 q.1.1.1.1 q.1.1.1.2 x q.2 :=
    w560296 w344057 (w804957 w344057) ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
  have hf : Primrec fun p : v167553 × ℕ => p.1.2.2.2.2.2.1.getD p.2 ([], []) :=
    (Primrec.list_getD ([], [])).comp
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
        (Primrec.snd.comp Primrec.fst))))))
      Primrec.snd
  exact w087431 (w344057.div (w344057.val (Primrec.fst.comp hf).to_comp hj) (w344057.val (Primrec.snd.comp hf).to_comp hj))
    fun _ _ => rfl

theorem w818119 (cl : w323431) (w344057 : w032250) : v425721 fun (p : v167553 × ℕ × List ℕ) x => p.1.2.v015178 p.1.1.1 p.1.1.2 x p.2.1 p.2.2 := by
  have hI : Primrec fun e : (v167553 × ℕ × List ℕ) × ℕ × ℕ => e.1.2.2.getD e.2.1 0 :=
    (Primrec.list_getD 0).comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) (Primrec.fst.comp Primrec.snd)
  have ha : Primrec fun e : (v167553 × ℕ × List ℕ) × ℕ × ℕ => e.1.1 := Primrec.fst.comp Primrec.fst
  have hb : Primrec fun e : (v167553 × ℕ × List ℕ) × ℕ × ℕ => e.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hl : Primrec fun e : (v167553 × ℕ × List ℕ) × ℕ × ℕ => e.2.2 := Primrec.snd.comp Primrec.snd
  have w237090 := w560296 w344057 (w909301 cl w344057) (ha.pair (hl.pair hI))
  have w131807 := w560296 w344057 (w909301 cl w344057) (ha.pair (hl.pair hb))
  have w151872 := w560296 w344057 (w804957 w344057) (ha.pair hI)
  have w010438 := w560296 w344057 (w804957 w344057) (ha.pair hb)
  have w023342 := w344057.div (w344057.sub (w344057.mul w237090 w010438) (w344057.mul w151872 w131807)) (w344057.pow w010438 (Computable.const 2))
  exact w087431 (w344057.det (Primrec.list_length.comp (w863091.comp Primrec.fst)).to_comp w023342) fun _ _ => rfl

end w439130.w824234.w725926
