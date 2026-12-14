import P.M10208

noncomputable section

namespace w439130.w824234

open V.w052580

namespace w725926

theorem w324540 (cl : w323431) (dl : w717639) (w344057 : w032250) :
    v310521 fun (a : (ℕ × List ℕ) × List v107705) η => v352400 a.1.1 a.1.2 a.2 η := by
  have w337249 : Primrec fun p : ((ℕ × List ℕ) × List v107705) × ℕ => p.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hmem : PrimrecPred fun p : ((ℕ × List ℕ) × List v107705) × ℕ => p.2 ∈ p.1.1.2 :=
    (PrimrecRel.comp Primrec.nat_lt (Primrec.list_idxOf.comp Primrec.snd w337249) (Primrec.list_length.comp w337249)).of_eq
      fun _ => List.idxOf_lt_length_iff
  have hQ : Primrec fun p : ((ℕ × List ℕ) × List v107705) × ℕ => p.1.2.getD p.2 [] :=
    (Primrec.list_getD []).comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  have hs := w766932 cl w344057 hQ (w344057.var Computable.snd) (w881087 w344057 w337249)
  exact w205501 (w344057.below (w344057.or (w980219 dl hmem) hs)
    (Primrec.fst.comp Primrec.fst).to_comp).1 fun _ _ => Iff.rfl

theorem w847894 (cl : w323431) (dl : w717639) (w344057 : w032250) :
    v310521 fun (a : v167553) η => a.2.v225906 a.1.1 a.1.2 η := by
  have hlen : Primrec fun a : v167553 => a.2.2.1.length :=
    Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have c1 : v310521 fun (a : v167553) x => a.2.1.val (v918387 a.1.2 x) ≠ 0 :=
    w205501 (w344057.not (w344057.eq (w702221 w344057) (w344057.int (Computable.const 0)))) fun _ _ => by simp
  have c2 : v310521 fun (a : v167553) x => a.2.v724479 a.1.1 a.1.2 x 0 = 1 :=
    w205501 (w344057.eq (w560296 w344057 (w804957 w344057) (Primrec.id.pair (Primrec.const 0)))
      (w344057.int (Computable.const 1))) fun _ _ => by simp
  have w915672 : v310521 fun (a : v167553) (_ : ℕ → ℂ) => a.2.2.2.1.length = a.2.2.1.length :=
    w980219 dl (PrimrecRel.comp Primrec.eq
      (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))) hlen)
  have w905775 : v310521 fun (a : v167553) x => ∀ j < a.2.2.1.length, a.2.v724479 a.1.1 a.1.2 x j ≠ 0 ∧
      w157996 (a.2.2.2.1.getD j []) (a.2.v724479 a.1.1 a.1.2 x j) (v918387 a.1.2 x) := by
    have r1 : v310521 fun (p : v167553 × ℕ) x => p.1.2.v724479 p.1.1.1 p.1.1.2 x p.2 ≠ 0 :=
      w205501 (w344057.not (w344057.eq (w804957 w344057) (w344057.int (Computable.const 0)))) fun _ _ => by simp
    have hQ : Primrec fun p : v167553 × ℕ => p.1.2.2.2.1.getD p.2 [] :=
      (Primrec.list_getD []).comp
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))) Primrec.snd
    have r2 : v310521 fun (p : v167553 × ℕ) x =>
        w157996 (p.1.2.2.2.1.getD p.2 []) (p.1.2.v724479 p.1.1.1 p.1.1.2 x p.2) (v918387 p.1.1.2 x) :=
      w766932 cl w344057 hQ (w804957 w344057)
        (w560296 w344057 (w379742 w344057) ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
    exact (w344057.below (w344057.and r1 r2) hlen.to_comp).1
  have w383179 : v310521 fun (a : v167553) x =>
      ∀ i < a.1.1, x i = 0 ∨ ∃ j < a.2.2.1.length, x i = a.2.v724479 a.1.1 a.1.2 x j := by
    have s : v310521 fun (q : (v167553 × ℕ) × ℕ) x => x q.1.2 = q.1.1.2.v724479 q.1.1.1.1 q.1.1.1.2 x q.2 :=
      w344057.eq (w344057.var (Primrec.snd.comp Primrec.fst).to_comp)
        (w560296 w344057 (w804957 w344057) ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
    have z : v310521 fun (p : v167553 × ℕ) x => x p.2 = 0 :=
      w205501 (w344057.eq (w344057.var Computable.snd) (w344057.int (Computable.const 0))) fun _ _ => by simp
    exact (w344057.below (w344057.or z (w344057.below s (hlen.comp Primrec.fst).to_comp).2) w681469.to_comp).1
  have w550517 : v310521 fun (a : v167553) x => ∀ l < a.1.2.length, w157996 (a.2.2.2.2.2.2.1.getD l [])
      (v918387 a.1.2 x l) (v918387 (List.range a.1.2.length) fun i =>
        a.2.v489398 a.1.1 a.1.2 x (i + 1) / a.2.v489398 a.1.1 a.1.2 x 0) := by
    have hQ : Primrec fun p : v167553 × ℕ => p.1.2.2.2.2.2.2.1.getD p.2 [] :=
      (Primrec.list_getD []).comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))))) Primrec.snd
    have hψ : v425721 fun (q : (v167553 × ℕ) × ℕ) x =>
        q.1.1.2.v489398 q.1.1.1.1 q.1.1.1.2 x (q.2 + 1) / q.1.1.2.v489398 q.1.1.1.1 q.1.1.1.2 x 0 :=
      w344057.div (w560296 w344057 (w959540 w344057) ((Primrec.fst.comp Primrec.fst).pair (Primrec.succ.comp Primrec.snd)))
        (w560296 w344057 (w959540 w344057) ((Primrec.fst.comp Primrec.fst).pair (Primrec.const 0)))
    have hpk := w344057.pick (T := fun p : v167553 × ℕ => List.range p.1.1.2.length)
      (Primrec.list_range.comp (Primrec.list_length.comp (w863091.comp Primrec.fst))).to_comp hψ
    exact (w344057.below (w766932 cl w344057 hQ (w379742 w344057) hpk)
      (Primrec.list_length.comp w863091).to_comp).1
  have w354342 : Primrec fun ν : (v167553 × ℕ) × ℕ => ν.1.1.2.2.2.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))))))
  have he : Primrec fun ν : (v167553 × ℕ) × ℕ => (ν.1.1.2.2.2.2.2.2.2.getD ν.1.2 []).getD ν.2 (0, []) :=
    (Primrec.list_getD (0, [])).comp ((Primrec.list_getD []).comp w354342 (Primrec.snd.comp Primrec.fst)) Primrec.snd
  have hL : v425721 fun (ν : (v167553 × ℕ) × ℕ) (_ : ℕ → ℂ) =>
      (((ν.1.1.2.2.2.2.2.2.2.getD ν.1.2 []).getD ν.2 (0, [])).1 : ℂ) + 1 :=
    w087431 (w073474 w344057 (Primrec.succ.comp (Primrec.fst.comp he))) fun _ _ => by simp
  have ha : Primrec fun z : (((v167553 × ℕ) × ℕ) × (v107705 × List (List ℕ))) × ℕ => z.1.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hb : Primrec fun z : (((v167553 × ℕ) × ℕ) × (v107705 × List (List ℕ))) × ℕ => z.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have w107972 := w344057.val (Primrec.fst.comp (Primrec.snd (α := (v167553 × ℕ) × ℕ) (β := v107705 × List (List ℕ)))).to_comp
    (w344057.div (w560296 w344057 (w804957 w344057) (ha.pair Primrec.snd)) (w560296 w344057 (w804957 w344057) (ha.pair hb)))
  have hrange : Primrec fun w : ((v167553 × ℕ) × ℕ) × (v107705 × List (List ℕ)) => List.range w.1.1.1.2.2.2.2.1 :=
    Primrec.list_range.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))))))
  have w728137 := w344057.prod (w560296 w344057 (w818119 cl w344057) (ha.pair (hb.pair ((Primrec.list_getD []).comp
    (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)))) hrange.to_comp
  have hsum := w344057.sum (w344057.mul w107972 w728137) (Primrec.snd.comp he).to_comp
  have w548892 := (w344057.below (w344057.below (w344057.eq (w344057.mul hL (w560296 w344057 (w959540 w344057) Primrec.fst)) hsum)
    (hlen.comp Primrec.fst).to_comp).1 (Primrec.succ.comp (Primrec.list_length.comp w863091)).to_comp).1
  exact w205501 (w344057.and c1 (w344057.and c2 (w344057.and w915672 (w344057.and w905775 (w344057.and w383179 (w344057.and w550517 w548892))))))
    fun _ _ => Iff.rfl

end w725926

theorem w278528 : w725926 := fun cl dl w344057 =>
  ⟨w725926.w847894 cl dl w344057, w725926.w324540 cl dl w344057⟩

end w439130.w824234
