import P.M34534
noncomputable section
namespace w439130.w618655.w390977
open MvPolynomial V.w052580 w824234 Encodable
open scoped Classical

def w890464 (r m n N i j l : ℕ) (x : ℕ → ℂ) (f : ℂ) : Prop :=
  x (2 * i) * v189870 1 x j = 0 ∨ w618655.v692232 N (f * x (2 * l + 1) ^ (m * n + 1) / (x (2 * i) ^ (m * n) * v189870 1 x j ^ n))
    fun u => if u % 2 = 0 then w618655.v036057 r x u / x (2 * i) else v189870 1 (w618655.v036057 r x) (u / 2) / v189870 1 x j

theorem v373408 (r : ℕ) (x : ℕ → ℂ) (m n N : ℕ) :
    w618655.v010796 r x m n N ↔ ∃ f, f ≠ 0 ∧ ∀ i < r, ∀ j ≤ 2 * r, ∀ l < r, w890464 r m n N i j l x f := Iff.rfl

abbrev w683118 : Type := (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ

theorem w722801 (T : v483322) : v310521 fun (p : w683118) w =>
    w890464 p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2.1 p.1.1.1.2.2.2 p.1.1.2 p.1.2 p.2 (fun k => w (2 * k)) (w 1) := by
  have pa : Primrec fun p : w683118 => p.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have pr : Primrec fun p : w683118 => p.1.1.1.1 := Primrec.fst.comp pa
  have pm : Primrec fun p : w683118 => p.1.1.1.2.1 := Primrec.fst.comp (Primrec.snd.comp pa)
  have w153357 : Primrec fun p : w683118 => p.1.1.1.2.2.1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp pa))
  have w069785 : Primrec fun p : w683118 => p.1.1.1.2.2.2 := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp pa))
  have pi : Primrec fun p : w683118 => p.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have pj : Primrec fun p : w683118 => p.1.2 := Primrec.snd.comp Primrec.fst
  have pl : Primrec fun p : w683118 => p.2 := Primrec.snd
  have two : Primrec fun s : ℕ × ℕ => 2 * s.2 := Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd
  have w453241 : Primrec fun s : (w683118 × ℕ) × ℕ => 2 * s.2 := Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd
  have hxi : v425721 fun (p : w683118) w => w (2 * (2 * p.1.1.2)) :=
    T.term.var (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 2) pi)).to_comp
  have hxl : v425721 fun (p : w683118) w => w (2 * (2 * p.2 + 1)) :=
    T.term.var (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) pl))).to_comp
  have hf : v425721 fun (_ : w683118) w => w 1 := T.term.var (Computable.const 1)
  have hcj : v425721 fun (p : w683118) w => v189870 1 (fun k => w (2 * k)) p.1.2 :=
    T.term.comp (w089027 T) (f := fun p : w683118 => p.1.2) (v := fun s : w683118 × ℕ => 2 * s.2) pj.to_comp
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to_comp
  have hy : v425721 fun (p : w683118) w => w 1 * w (2 * (2 * p.2 + 1)) ^ (p.1.1.1.2.1 * p.1.1.1.2.2.1 + 1) /
      (w (2 * (2 * p.1.1.2)) ^ (p.1.1.1.2.1 * p.1.1.1.2.2.1) * v189870 1 (fun k => w (2 * k)) p.1.2 ^ p.1.1.1.2.2.1) :=
    T.term.div (T.term.mul hf (T.term.pow hxl (Primrec.succ.comp (Primrec.nat_mul.comp pm w153357)).to_comp))
      (T.term.mul (T.term.pow hxi (Primrec.nat_mul.comp pm w153357).to_comp) (T.term.pow hcj w153357.to_comp))
  have w469651 : v425721 fun (q : w683118 × ℕ) w => w618655.v036057 q.1.1.1.1.1 (fun k => w (2 * k)) q.2 :=
    T.term.comp (w129325 T) (f := fun q : w683118 × ℕ => (q.1.1.1.1.1, q.2)) (v := fun s : (w683118 × ℕ) × ℕ => 2 * s.2)
      (Primrec.pair (pr.comp Primrec.fst) Primrec.snd).to_comp w453241.to_comp
  have hcc : v425721 fun (q : w683118 × ℕ) w => v189870 1 (w618655.v036057 q.1.1.1.1.1 fun k => w (2 * k)) (q.2 / 2) :=
    T.term.comp (w614089 T) (f := fun q : w683118 × ℕ => (q.1.1.1.1.1, q.2 / 2))
      (v := fun s : (w683118 × ℕ) × ℕ => 2 * s.2)
      (Primrec.pair (pr.comp Primrec.fst) (Primrec.nat_div.comp Primrec.snd (Primrec.const 2))).to_comp w453241.to_comp
  have w464936 : v425721 fun (q : w683118 × ℕ) w => w (2 * (2 * q.1.1.1.2)) :=
    T.term.var (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 2)
      (pi.comp Primrec.fst))).to_comp
  have w022902 : v425721 fun (q : w683118 × ℕ) w => v189870 1 (fun k => w (2 * k)) q.1.1.2 :=
    T.term.comp (w089027 T) (f := fun q : w683118 × ℕ => q.1.1.2) (v := fun s : (w683118 × ℕ) × ℕ => 2 * s.2)
      (pj.comp Primrec.fst).to_comp w453241.to_comp
  have hz : v425721 fun (q : w683118 × ℕ) w => if q.2 % 2 = 0 then w618655.v036057 q.1.1.1.1.1 (fun k => w (2 * k)) q.2 /
      w (2 * (2 * q.1.1.1.2)) else v189870 1 (w618655.v036057 q.1.1.1.1.1 fun k => w (2 * k)) (q.2 / 2) /
        v189870 1 (fun k => w (2 * k)) q.1.1.2 :=
    T.term.ite (b := fun q : w683118 × ℕ => q.2 % 2 = 0)
      (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0)).computablePred
      (T.term.div w469651 w464936) (T.term.div hcc w022902)
  have h0 := w146825 T (T.term.mul hxi hcj)
  have hc := w471170 T (N := fun p : w683118 => p.1.1.1.2.2.2) w069785.to_comp hy hz
  exact w649538 (T.term.or h0 hc) fun p w => Iff.rfl

theorem w761050 (T : v483322) : v750849 fun (a : ℕ × ℕ × ℕ × ℕ) x => w618655.v010796 a.1 x a.2.1 a.2.2.1 a.2.2.2 := by
  have h2 := (T.term.below (w722801 T) (n := fun q : ((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ => q.1.1.1)
    (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).to_comp).1
  have h1 := w083935 T h2 (n := fun s : (ℕ × ℕ × ℕ × ℕ) × ℕ => 2 * s.1.1)
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.fst)).to_comp
  have h0 := (T.term.below h1 (n := fun a : ℕ × ℕ × ℕ × ℕ => a.1) Computable.fst).1
  have hf := w241110 T (T.term.var (f := fun _ : ℕ × ℕ × ℕ × ℕ => 1) (Computable.const 1)) (v087576 T)
  refine w926459 (w871941 T (T.term.and hf h0).1) fun a x => ?_
  simp only [w231015, w610320, v373408]
  constructor
  · rintro ⟨f, hf, h⟩
    exact ⟨fun _ => f, hf, h⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨y 0, hy, h⟩

end w439130.w618655.w390977
