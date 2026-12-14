import P.M34534
noncomputable section
namespace w439130.w618655.w390977
open MvPolynomial V.w052580 w824234 Encodable
open scoped Classical

theorem w559868 (T : v483322) : v750849 fun (a : List v107705 × ℕ) x => w618655.Proj a.1 a.2 x := by
  have w573381 : Primrec fun s : (List v107705 × ℕ) × ℕ => if s.2 < 2 * s.1.2 then 2 * s.2 else 2 * s.2 + 1 :=
    Primrec.ite (Primrec.nat_lt.comp Primrec.snd (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.fst)))
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd))
  have hR : v750849 fun (a : List v107705 × ℕ) w =>
      v922859 a.1 fun i => w (if i < 2 * a.2 then 2 * i else 2 * i + 1) :=
    w870796 T w646146 (f := fun a : List v107705 × ℕ => a.1) Computable.fst w573381.to_comp fun _ _ => Iff.rfl
  refine w926459 (w871941 T hR) fun a x => ?_
  have e : ∀ y : ℕ → ℂ, (fun i => w392675 x y (if i < 2 * a.2 then 2 * i else 2 * i + 1)) =
      fun i => if i < 2 * a.2 then x i else y i := fun y => by
    funext i
    split_ifs <;> simp
  show (∃ y, _) ↔ _
  exact exists_congr fun y => by rw [e y]

theorem w723048 (T : v483322) : v310521 fun (r : ℕ) x => w618655.w383403 r x := by
  have h1 : v310521 fun (p : ℕ × ℕ) x => x (2 * p.2) ≠ 0 :=
    w241110 T (T.term.var (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to_comp) (v087576 T)
  have h2 : v310521 fun (p : ℕ × ℕ) x => x (2 * p.2 + 1) ≠ 0 :=
    w241110 T (T.term.var (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to_comp)
      (v087576 T)
  exact w649538 (T.term.and (T.term.below h1 (n := fun r : ℕ => r) Computable.id).2
    (T.term.below h2 (n := fun r : ℕ => r) Computable.id).2) fun _ _ => Iff.rfl

def w884140 (r n N l i e : ℕ) (x γ : ℕ → ℂ) (τ f : ℂ) : Prop :=
  x (2 * l + 1) = 0 ∨ w618655.v692232 N (f * x (2 * i) ^ n * τ ^ e / x (2 * l + 1) ^ n)
    fun u => if u % 2 = 0 then γ (u / 2) else w618655.v036057 r x u / x (2 * l + 1)

theorem v668974 (r : ℕ) (x : ℕ → ℂ) (n N : ℕ) (γ : ℕ → ℂ) (τ : ℂ) :
    w618655.v169189 r x n N γ τ ↔ ∃ f, f ≠ 0 ∧ ∀ l < r, ∀ i < r, ∀ e ≤ 1, w884140 r n N l i e x γ τ f := Iff.rfl

abbrev w828776 : Type := (((ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ

theorem w144832 (T : v483322) : v310521 fun (p : w828776) w =>
    w884140 p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2 p.1.1.2 p.1.2 p.2 (fun k => w (2 * (2 * k + 1)))
      (fun k => w (2 * (2 * (k + 1)))) (w (2 * 0)) (w 1) := by
  have pa : Primrec fun p : w828776 => p.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have pr : Primrec fun p : w828776 => p.1.1.1.1 := Primrec.fst.comp pa
  have w153357 : Primrec fun p : w828776 => p.1.1.1.2.1 := Primrec.fst.comp (Primrec.snd.comp pa)
  have w069785 : Primrec fun p : w828776 => p.1.1.1.2.2 := Primrec.snd.comp (Primrec.snd.comp pa)
  have pl : Primrec fun p : w828776 => p.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have pi : Primrec fun p : w828776 => p.1.2 := Primrec.snd.comp Primrec.fst
  have w855738 : Primrec fun p : w828776 => p.2 := Primrec.snd
  have w672347 : ∀ {γ : Type} [Primcodable γ] {g : γ → ℕ}, Primrec g → Primrec fun c => 2 * (2 * g c + 1) :=
    fun hg => Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hg))
  have hxl : v425721 fun (p : w828776) w => w (2 * (2 * (2 * p.1.1.2 + 1) + 1)) :=
    T.term.var (w672347 (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) pl))).to_comp
  have hxi : v425721 fun (p : w828776) w => w (2 * (2 * (2 * p.1.2) + 1)) :=
    T.term.var (w672347 (Primrec.nat_mul.comp (Primrec.const 2) pi)).to_comp
  have hτ : v425721 fun (_ : w828776) w => w (2 * 0) := T.term.var (Computable.const (2 * 0))
  have hf : v425721 fun (_ : w828776) w => w 1 := T.term.var (Computable.const 1)
  have hy : v425721 fun (p : w828776) w => w 1 * w (2 * (2 * (2 * p.1.2) + 1)) ^ p.1.1.1.2.1 * w (2 * 0) ^ p.2 /
      w (2 * (2 * (2 * p.1.1.2 + 1) + 1)) ^ p.1.1.1.2.1 :=
    T.term.div (T.term.mul (T.term.mul hf (T.term.pow hxi w153357.to_comp)) (T.term.pow hτ w855738.to_comp))
      (T.term.pow hxl w153357.to_comp)
  have hγ : v425721 fun (q : w828776 × ℕ) w => w (2 * (2 * (q.2 / 2 + 1))) :=
    T.term.var (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.succ.comp (Primrec.nat_div.comp Primrec.snd (Primrec.const 2))))).to_comp
  have w469651 : v425721 fun (q : w828776 × ℕ) w => w618655.v036057 q.1.1.1.1.1 (fun k => w (2 * (2 * k + 1))) q.2 :=
    T.term.comp (w129325 T) (f := fun q : w828776 × ℕ => (q.1.1.1.1.1, q.2))
      (v := fun s : (w828776 × ℕ) × ℕ => 2 * (2 * s.2 + 1))
      (Primrec.pair (pr.comp Primrec.fst) Primrec.snd).to_comp (w672347 Primrec.snd).to_comp
  have w314763 : v425721 fun (q : w828776 × ℕ) w => w (2 * (2 * (2 * q.1.1.1.2 + 1) + 1)) :=
    T.term.var (w672347 (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (pl.comp Primrec.fst)))).to_comp
  have hz : v425721 fun (q : w828776 × ℕ) w => if q.2 % 2 = 0 then w (2 * (2 * (q.2 / 2 + 1))) else
      w618655.v036057 q.1.1.1.1.1 (fun k => w (2 * (2 * k + 1))) q.2 / w (2 * (2 * (2 * q.1.1.1.2 + 1) + 1)) :=
    T.term.ite (b := fun q : w828776 × ℕ => q.2 % 2 = 0)
      (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0)).computablePred
      hγ (T.term.div w469651 w314763)
  have h0 := w146825 T hxl
  have hc := w471170 T (N := fun p : w828776 => p.1.1.1.2.2) w069785.to_comp hy hz
  exact w649538 (T.term.or h0 hc) fun p w => Iff.rfl

theorem w460039 (T : v483322) : v750849 fun (b : ℕ × ℕ × ℕ) u =>
    w618655.v169189 b.1 (fun i => u (2 * i + 1)) b.2.1 b.2.2 (fun i => u (2 * (i + 1))) (u 0) := by
  have h2 := w083935 T (w144832 T) (n := fun _ => 1) (Computable.const 1)
  have h1 := (T.term.below h2 (n := fun q : (ℕ × ℕ × ℕ) × ℕ => q.1.1)
    (Primrec.fst.comp Primrec.fst).to_comp).1
  have h0 := (T.term.below h1 (n := fun b : ℕ × ℕ × ℕ => b.1) Computable.fst).1
  have hf := w241110 T (T.term.var (f := fun _ : ℕ × ℕ × ℕ => 1) (Computable.const 1)) (v087576 T)
  refine w926459 (w871941 T (T.term.and hf h0).1) fun b u => ?_
  simp only [w231015, w610320, Nat.mul_zero, w799422, v668974]
  constructor
  · rintro ⟨f, hf, h⟩
    exact ⟨fun _ => f, hf, h⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨y 0, hy, h⟩

theorem w160401 (T : v483322) : v750849 fun (a : List v107705 × ℕ × ℕ × ℕ) z => ∃ x, w618655.Proj a.1 a.2.1 x ∧
    w618655.w383403 a.2.1 x ∧ w618655.v169189 a.2.1 x a.2.2.1 a.2.2.2 (fun i => z (i + 1)) (z 0) := by
  have odd : Computable fun s : (List v107705 × ℕ × ℕ × ℕ) × ℕ => 2 * s.2 + 1 :=
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to_comp
  have hP : v750849 fun (a : List v107705 × ℕ × ℕ × ℕ) w => w618655.Proj a.1 a.2.1 fun i => w (2 * i + 1) :=
    w870796 T (w559868 T) (f := fun a : List v107705 × ℕ × ℕ × ℕ => (a.1, a.2.1))
      (Computable.pair Computable.fst (Computable.fst.comp Computable.snd)) odd fun _ _ => Iff.rfl
  have hL : v750849 fun (a : List v107705 × ℕ × ℕ × ℕ) w => w618655.w383403 a.2.1 fun i => w (2 * i + 1) :=
    w870796 T (w723048 T).1 (f := fun a : List v107705 × ℕ × ℕ × ℕ => a.2.1)
      (Computable.fst.comp Computable.snd) odd fun _ _ => Iff.rfl
  have hN : v750849 fun (a : List v107705 × ℕ × ℕ × ℕ) w =>
      w618655.v169189 a.2.1 (fun i => w (2 * i + 1)) a.2.2.1 a.2.2.2 (fun i => w (2 * (i + 1))) (w 0) :=
    w870796 T (w460039 T) (f := fun a : List v107705 × ℕ × ℕ × ℕ => a.2)
      (v := fun s : (List v107705 × ℕ × ℕ × ℕ) × ℕ => s.2) Computable.snd Computable.snd fun _ _ => Iff.rfl
  refine w926459 (w871941 T (T.w773799.and hP (T.w773799.and hL hN))) fun a z => ?_
  simp only [w329752, w610320, w799422]

end w439130.w618655.w390977
